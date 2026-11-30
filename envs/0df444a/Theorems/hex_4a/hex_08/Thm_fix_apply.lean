-- Prove2me | Theorems.hex_4a.hex_08.Thm_fix_apply
-- name    : fix_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:15:47.801994+00:00
-- url     : https://prove2.me/theorems/4a08b2b0-0fdb-473d-8f04-2fbb60ead343
-- title:
--   fix apply: fix apply
-- statement:
--   The fix apply construction uses the fix apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L546-L548
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L546-L548

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise

theorem fix_apply {d : ℕ} (F : (Fin (d + 1) → ℝ) → ENNReal) (x : Fin d → ℝ) (y : Fin 1 → ℝ)
    : fix F x y = F (append x y) := by sorry
