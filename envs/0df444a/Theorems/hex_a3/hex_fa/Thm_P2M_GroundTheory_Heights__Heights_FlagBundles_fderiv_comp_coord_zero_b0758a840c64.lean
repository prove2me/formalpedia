-- Prove2me | Theorems.hex_a3.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_fderiv_comp_coord_zero_b0758a840c64
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_fderiv_comp_coord_zero_b0758a840c64
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:42:36.029551+00:00
-- url     : https://prove2.me/theorems/a3fa2e08-4486-5b3a-b8a1-e79460e9908c
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles fderiv comp coord zero b0758a840c64: P2 M Ground Theory Heights  Heights Flag Bundles fderiv comp coord zero b0758a840c64
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles fderiv comp coord zero b0758a840c64 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles fderiv comp coord zero b0758a840c64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PCompactPairCurveForm.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PCompactPairCurveForm.lean#L11-L16

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_e2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PCompactPairCurveForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory
open scoped ComplexConjugate

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_fderiv_comp_coord_zero_b0758a840c64 (h : ℂ → ℂ) (z : Fin 1 → ℂ) (hh : DifferentiableAt ℝ h (z 0))
    (v : Fin 1 → ℂ) :
    fderiv ℝ (fun w : Fin 1 → ℂ => h (w 0)) z v = fderiv ℝ h (z 0) (v 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«fderiv_comp_coord_zero» := P2M_GroundTheory_Heights__Heights_FlagBundles_fderiv_comp_coord_zero_b0758a840c64
