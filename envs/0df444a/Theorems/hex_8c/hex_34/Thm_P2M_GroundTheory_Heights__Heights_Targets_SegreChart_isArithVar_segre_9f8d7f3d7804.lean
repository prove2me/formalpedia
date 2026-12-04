-- Prove2me | Theorems.hex_8c.hex_34.Thm_P2M_GroundTheory_Heights__Heights_Targets_SegreChart_isArithVar_segre_9f8d7f3d7804
-- name    : P2M_GroundTheory_Heights__Heights_Targets_SegreChart_isArithVar_segre_9f8d7f3d7804
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:00:40.666857+00:00
-- url     : https://prove2.me/theorems/8c346110-fb00-5f53-a93b-6b728c08e7a4
-- title:
--   P2 M Ground Theory Heights  Heights Targets Segre Chart is Arith Var segre 9f8d7f3d7804: P2 M Ground Theory Heights  Heights Targets Segre Chart is Arith Var segre 9f8d7f3d7804
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Segre Chart is Arith Var segre 9f8d7f3d7804 construction uses the P2 M Ground Theory Heights  Heights Targets Segre Chart is Arith Var segre 9f8d7f3d7804 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/SegreChart.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/SegreChart.lean#L83-L88

import Mathlib
import Definitions.hex_7b.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveClosedPointChart
import Definitions.hex_30.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_Assembly
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
import Definitions.hex_55.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.SegreChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_SegreChart_isArithVar_segre_9f8d7f3d7804 [DecidableEq K] [CharZero Ω] {y : (Σ k, ι k) → Ω} (hP : IsArithVar (mCoordIdeal y) 1)
    (f : ∀ k, ι k) (hf : ∀ k, y ⟨k, f k⟩ ≠ 0) : IsArithVar (mCoordIdeal (segre y)) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«SegreChart».«isArithVar_segre» := P2M_GroundTheory_Heights__Heights_Targets_SegreChart_isArithVar_segre_9f8d7f3d7804
