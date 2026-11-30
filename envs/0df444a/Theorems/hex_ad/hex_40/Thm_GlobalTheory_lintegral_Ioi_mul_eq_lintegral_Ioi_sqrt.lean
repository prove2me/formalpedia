-- Prove2me | Theorems.hex_ad.hex_40.Thm_GlobalTheory_lintegral_Ioi_mul_eq_lintegral_Ioi_sqrt
-- name    : GlobalTheory.lintegral_Ioi_mul_eq_lintegral_Ioi_sqrt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:03:09.778331+00:00
-- url     : https://prove2.me/theorems/ad406bd8-9e74-469b-846b-85b6e41dcdb8
-- title:
--   Global Theory: lintegral Ioi mul eq lintegral Ioi sqrt
-- statement:
--   The Global Theory construction uses the lintegral Ioi mul eq lintegral Ioi sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LintegralComplexEqLintegralSqrtMulExp.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LintegralComplexEqLintegralSqrtMulExp.lean#L7-L16

import Mathlib
import Definitions.hex_a9.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImageSqIoi
import Definitions.hex_42.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.lintegral_Ioi_mul_eq_lintegral_Ioi_sqrt (G : ℝ → ENNReal) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * G r
      = ∫⁻ u in Set.Ioi (0 : ℝ), (2 : ENNReal)⁻¹ * G (Real.sqrt u) := by sorry
