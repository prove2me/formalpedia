-- Prove2me | Theorems.hex_5c.hex_d0.Thm_GlobalTheory_setIntegral_Ioo_pow_mul_div
-- name    : GlobalTheory.setIntegral_Ioo_pow_mul_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:45.272777+00:00
-- url     : https://prove2.me/theorems/5cd0e870-0312-4dc9-9dfd-97e0bd6ab33c
-- title:
--   Global Theory: set Integral Ioo pow mul div
-- statement:
--   The Global Theory construction uses the set Integral Ioo pow mul div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SizeIntegralsAndCardCompositions.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SizeIntegralsAndCardCompositions.lean#L43-L57

import Mathlib
import Definitions.hex_59.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizeIntegralsAndCardCompositions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset
open GlobalTheory

theorem GlobalTheory.setIntegral_Ioo_pow_mul_div (c m : ℕ) (hm : 1 ≤ m) (hc : 1 ≤ c) :
    0 ≤ ∫ t in Set.Ioo (0 : ℝ) (1 / 2), t ^ (c * m) * ((c : ℝ) / t) ∧
    ∫ t in Set.Ioo (0 : ℝ) (1 / 2), t ^ (c * m) * ((c : ℝ) / t) ≤ 1 := by sorry
