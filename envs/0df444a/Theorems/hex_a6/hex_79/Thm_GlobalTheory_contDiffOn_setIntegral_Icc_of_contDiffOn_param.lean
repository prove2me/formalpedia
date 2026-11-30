-- Prove2me | Theorems.hex_a6.hex_79.Thm_GlobalTheory_contDiffOn_setIntegral_Icc_of_contDiffOn_param
-- name    : GlobalTheory.contDiffOn_setIntegral_Icc_of_contDiffOn_param
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:32.758854+00:00
-- url     : https://prove2.me/theorems/a6793ae5-2b50-5abb-ba7c-0f7745a38542
-- title:
--   Global Theory: cont Diff On set Integral Icc of cont Diff On param
-- statement:
--   The Global Theory construction uses the cont Diff On set Integral Icc of cont Diff On param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothIntegralOverUnitCube.lean#L7-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothIntegralOverUnitCube.lean#L7-L53

import Mathlib
import Definitions.hex_53.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothIntegralOverUnitCube
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.contDiffOn_setIntegral_Icc_of_contDiffOn_param :
    ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] (O : Set E)
      (F : E × (ι → ℝ) → ℂ), IsOpen O → ContDiffOn ℝ ∞ F (O ×ˢ Set.univ) →
      ContDiffOn ℝ ∞ (fun v => ∫ x in Icc (0 : ι → ℝ) 1, F (v, x)) O := by sorry
