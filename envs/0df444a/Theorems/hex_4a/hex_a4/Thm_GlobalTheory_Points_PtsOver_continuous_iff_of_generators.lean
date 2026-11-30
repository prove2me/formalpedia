-- Prove2me | Theorems.hex_4a.hex_a4.Thm_GlobalTheory_Points_PtsOver_continuous_iff_of_generators
-- name    : GlobalTheory.Points.PtsOver.continuous_iff_of_generators
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:34.65623+00:00
-- url     : https://prove2.me/theorems/4aa46abd-96e8-5c6d-8949-d03c3c863ffe
-- title:
--   Pts Over: continuous iff of generators
-- statement:
--   The Pts Over construction uses the continuous iff of generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L453-L466
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L453-L466

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CommRingCat.HomTopology
variable {C : Type} [CommRing C] [TopologicalSpace C] {X Y : Scheme.{0}}
variable [IsTopologicalRing C]
variable [IsLocalRing C] [IsOpenUnits C]

theorem GlobalTheory.Points.PtsOver.continuous_iff_of_generators {R : Type} [CommRing R] {p : X ⟶ Sp R} {t : Sp C ⟶ Sp R}
    {B : Type*} [TopologicalSpace B] {e : B → PtsOver p t} {ι : Sort*}
    {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hcov : iSup U = ⊤) {s : ∀ i, Set Γ(X, U i)}
    (hs : ∀ i, Subring.closure (Set.range (constFn p (U i)) ∪ s i) = ⊤) :
    Continuous e ↔ ∀ i, IsOpen {b | ⊤ ≤ (e b).1 ⁻¹ᵁ U i} ∧
      ∀ f ∈ s i, ContinuousOn (fun b => valR (e b).1 (U i) f) {b | ⊤ ≤ (e b).1 ⁻¹ᵁ U i} := by sorry
