-- Prove2me | Theorems.hex_97.hex_fc.Thm_fix_measurable
-- name    : fix_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:15:04.160149+00:00
-- url     : https://prove2.me/theorems/97fc791c-4819-5908-b28c-e9751ac5fe22
-- title:
--   fix measurable: fix measurable
-- statement:
--   The fix measurable construction uses the fix measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L541-L544
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L541-L544

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise

theorem fix_measurable {d : ℕ} {F : (Fin (d + 1) → ℝ) → ENNReal} (hF : Measurable F) (x : Fin d → ℝ)
    : Measurable (fix F x) := by sorry
