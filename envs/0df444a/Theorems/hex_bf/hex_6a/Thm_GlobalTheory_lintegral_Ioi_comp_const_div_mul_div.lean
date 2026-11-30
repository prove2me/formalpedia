-- Prove2me | Theorems.hex_bf.hex_6a.Thm_GlobalTheory_lintegral_Ioi_comp_const_div_mul_div
-- name    : GlobalTheory.lintegral_Ioi_comp_const_div_mul_div
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:37:08.345294+00:00
-- url     : https://prove2.me/theorems/bf6a0fc4-db06-553f-8961-b4ca2d5fbbc2
-- title:
--   Global Theory: lintegral Ioi comp const div mul div
-- statement:
--   The Global Theory construction uses the lintegral Ioi comp const div mul div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralIoiCompConstDivChangeOfVar.lean#L9-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralIoiCompConstDivChangeOfVar.lean#L9-L59

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_7e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralIoiCompConstDivChangeOfVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
open GlobalTheory

theorem GlobalTheory.lintegral_Ioi_comp_const_div_mul_div :
    ∀ (κ : ℝ), 0 < κ → ∀ w : ℝ → ENNReal, Measurable w →
      ∫⁻ t in Set.Ioi (0 : ℝ), w (κ / t) * ENNReal.ofReal t / ENNReal.ofReal t =
        ENNReal.ofReal κ * ∫⁻ t in Set.Ioi (0 : ℝ), w t / ENNReal.ofReal (t ^ 2) := by sorry
