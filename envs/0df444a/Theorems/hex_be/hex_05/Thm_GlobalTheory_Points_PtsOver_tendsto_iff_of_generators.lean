-- Prove2me | Theorems.hex_be.hex_05.Thm_GlobalTheory_Points_PtsOver_tendsto_iff_of_generators
-- name    : GlobalTheory.Points.PtsOver.tendsto_iff_of_generators
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:35:52.921267+00:00
-- url     : https://prove2.me/theorems/be05b00c-120a-5154-a1c7-8209495d2bc3
-- title:
--   Pts Over: tendsto iff of generators
-- statement:
--   The Pts Over construction uses the tendsto iff of generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L428-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L428-L440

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

theorem GlobalTheory.Points.PtsOver.tendsto_iff_of_generators {R : Type} [CommRing R] {p : X ⟶ Sp R} {t : Sp C ⟶ Sp R}
    {B : Type*} {e : B → PtsOver p t} {l : Filter B} {x : PtsOver p t} {U : X.Opens}
    (hU : IsAffineOpen U) (hx : ⊤ ≤ x.1 ⁻¹ᵁ U) {s : Set Γ(X, U)}
    (hs : Subring.closure (Set.range (constFn p U) ∪ s) = ⊤) :
    Tendsto e l (𝓝 x) ↔ (∀ᶠ b in l, ⊤ ≤ (e b).1 ⁻¹ᵁ U) ∧
      ∀ f ∈ s, Tendsto (fun b => valR (e b).1 U f) l (𝓝 (valR x.1 U f)) := by sorry
