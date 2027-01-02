/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Group.Lattice.Stabilizer
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.Topology.Algebra.Group.Quotient.RightRel
import TauCeti.Topology.Algebra.GroupAction.Covering
import TauCeti.Topology.Algebra.GroupAction.Transitive

/-!
# Unimodularity from finite invariant volume

Let a σ-compact locally compact group `G` act continuously and transitively on a
first-countable Hausdorff Baire space `X` with measurable open sets. Suppose a point has
a discrete stabilizer.

A nonzero invariant measure that is finite on compact sets gives a right invariant
measure on the right coset space of the stabilizer. Thus the modular characters of the
group and the stabilizer agree on the stabilizer. The latter character is trivial.

If an invariant measure is finite and nonzero, the stabilizer is a lattice. Hence every
left Haar measure is right invariant. This argument only requires open sets to be measurable.

## References

* R. Boutonnet, [*Lattices in semi-simple Lie groups*](
  https://www.math.u-bordeaux.fr/~rboutonnet/Lecture_notes_2019.pdf),
  Corollary 1.18, for unimodularity.
-/

public section

open MulAction Set
open scoped NNReal

namespace MeasureTheory

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SigmaCompactSpace G] [LocallyCompactSpace G]
  [TopologicalSpace X] [T2Space X] [BaireSpace X] [FirstCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
  (μ : Measure X) [NeZero μ] [SMulInvariantMeasure G X μ]

variable [IsFiniteMeasureOnCompacts μ] in
include μ in
/-- For a continuous transitive action of a σ-compact locally compact group on a
first-countable Hausdorff Baire space with measurable open sets, let a nonzero
invariant measure be finite on compact sets. The modular character is trivial on
each discrete stabilizer. -/
theorem modularCharacter_eq_one_of_mem_stabilizer {x : X}
    [DiscreteTopology (stabilizer G x)] {g : G} (hg : g ∈ stabilizer G x) :
    Measure.modularCharacter g = 1 := by
  have hc : Continuous (fun a : G ↦ a • x) := continuous_id.smul continuous_const
  have := hc.continuousAt.t2Space_of_discreteTopology_stabilizer
  obtain ⟨V, hV, h1, hi⟩ := TauCeti.isLocallyInjective_smul_const (H := G) (y := x) 1
  have : SecondCountableTopology G := TauCeti.secondCountableTopology_of_injOn_smul x hc
    (isOpenMap_smul_of_sigmaCompact x) hV h1 hi
  borelize G
  let Γ := stabilizer G x
  have : IsClosed (Γ : Set G) := Γ.isClosed_of_discreteTopology
  let e : orbitRel.Quotient Γ G ≃ₜ X :=
    (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel Γ).trans
      (TauCeti.quotientStabilizerHomeomorphOfSigmaCompact G x)
  -- Inversion changes a right coset to a left coset before the orbit map acts.
  have he (a : G) : e (Quotient.mk (orbitRel Γ G) a) = a⁻¹ • x :=
    (congrArg (TauCeti.quotientStabilizerHomeomorphOfSigmaCompact G x)
      (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel_mk Γ a)).trans
        (TauCeti.quotientStabilizerHomeomorphOfSigmaCompact_mk G x a⁻¹)
  let ν := μ.map e.symm
  have : NeZero ν :=
    ⟨(Measure.map_ne_zero_iff e.symm.measurable.aemeasurable).mpr (NeZero.ne μ)⟩
  have : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.map_apply e.symm.measurable hK.measurableSet]
    exact (e.symm.isCompact_preimage.2 hK).measure_lt_top
  have : SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν := by
    -- Right translation on the quotient acts on the space by the inverse element.
    let : SMul Gᵐᵒᵖ X := ⟨fun u y ↦ u.unop⁻¹ • y⟩
    have : SMulInvariantMeasure Gᵐᵒᵖ X μ :=
      ⟨fun u _ hs ↦ SMulInvariantMeasure.measure_preimage_smul u.unop⁻¹ hs⟩
    refine smulInvariantMeasure_map μ e.symm ?_ e.symm.measurable
    intro u y
    obtain ⟨q, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply]
    apply e.injective
    rw [e.apply_symm_apply]
    induction q using Quotient.inductionOn with
    | _ a =>
      -- On representatives, the two actions are inverse translation and right multiplication.
      change u.unop⁻¹ • e (Quotient.mk (orbitRel Γ G) a) =
        e (Quotient.mk (orbitRel Γ G) (a * u.unop))
      rw [he, he, mul_inv_rev, mul_smul]
  rw [Γ.modularCharacter_coe_eq_of_smulInvariantMeasure (ρ := ν) ⟨g, hg⟩,
    TauCeti.modularCharacter_eq_one_of_discreteTopology]

variable [IsFiniteMeasure μ]

variable [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure] in
include μ in
/-- Let a σ-compact locally compact group act continuously and transitively on a
first-countable Hausdorff Baire space with measurable open sets and a finite nonzero
invariant measure. If one stabilizer is discrete, every left Haar measure is right invariant. -/
theorem Measure.isMulRightInvariant_of_discreteTopology_stabilizer (x : X)
    [DiscreteTopology (stabilizer G x)] : m.IsMulRightInvariant := by
  have hc : Continuous (fun a : G ↦ a • x) := continuous_id.smul continuous_const
  obtain ⟨V, hV, h1, hi⟩ := TauCeti.isLocallyInjective_smul_const (H := G) (y := x) 1
  have : SecondCountableTopology G := TauCeti.secondCountableTopology_of_injOn_smul x hc
    (isOpenMap_smul_of_sigmaCompact x) hV h1 hi
  have hpos : 0 < μ (orbit G x) := by
    rw [orbit_eq_univ]
    exact Measure.measure_univ_pos.mpr (NeZero.ne μ)
  exact (isLattice_stabilizer_of_orbit hc hpos (measure_lt_top μ _) m).isMulRightInvariant

include μ in
/-- For a continuous transitive action of a σ-compact locally compact group on a
first-countable Hausdorff Baire space with measurable open sets and a finite nonzero
invariant measure, one discrete stabilizer implies that the modular character is trivial. -/
theorem modularCharacter_eq_one_of_discreteTopology_stabilizer (x : X)
    [DiscreteTopology (stabilizer G x)] :
    (Measure.modularCharacter : G →* ℝ≥0) = 1 := by
  borelize G
  have := Measure.isMulRightInvariant_of_discreteTopology_stabilizer μ (Measure.haar : Measure G) x
  exact Measure.modularCharacter_eq_one_of_isMulRightInvariant (Measure.haar : Measure G)

end MeasureTheory
