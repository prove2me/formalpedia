-- Prove2me | Theorems.hex_57.hex_04.Thm_P2M_GroundTheory_Heights__Heights_SliceCutOffLimit_vecCons_eq_affine_f128c6b86fbe
-- name    : P2M_GroundTheory_Heights__Heights_SliceCutOffLimit_vecCons_eq_affine_f128c6b86fbe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:19:17.261879+00:00
-- url     : https://prove2.me/theorems/5704991f-ce3f-5003-a128-9bfe432d66c4
-- title:
--   P2 M Ground Theory Heights  Heights Slice Cut Off Limit vec Cons eq affine f128c6b86fbe: P2 M Ground Theory Heights  Heights Slice Cut Off Limit vec Cons eq affine f128c6b86fbe
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Cut Off Limit vec Cons eq affine f128c6b86fbe construction uses the P2 M Ground Theory Heights  Heights Slice Cut Off Limit vec Cons eq affine f128c6b86fbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutOffLimit.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutOffLimit.lean#L15-L20

import Mathlib
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_16.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutBoundary
import Definitions.hex_c5.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_SliceCut
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_2a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutOffLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff

theorem P2M_GroundTheory_Heights__Heights_SliceCutOffLimit_vecCons_eq_affine_f128c6b86fbe {n e : ℕ} (h : HermNorm n) (G : (Fin n → ℂ) → ℝ) :
    (vecCons G fun (_ : Fin e) x => Real.log (h.dualNorm x)) =
      fun k x => (vecCons (0 : ℝ) fun (_ : Fin e) => (1 : ℝ)) k * Real.log (h.dualNorm x) +
        (vecCons G fun (_ : Fin e) (_ : Fin n → ℂ) => (0 : ℝ)) k x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceCutOffLimit».«vecCons_eq_affine» := P2M_GroundTheory_Heights__Heights_SliceCutOffLimit_vecCons_eq_affine_f128c6b86fbe
