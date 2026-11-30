-- Prove2me | Theorems.hex_58.hex_e7.Thm_append_measurable
-- name    : append_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:15:11.099396+00:00
-- url     : https://prove2.me/theorems/58e796ce-bef9-446d-b0cb-a8a21052bad1
-- title:
--   append measurable: append measurable
-- statement:
--   The append measurable construction uses the append measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L514-L520
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L514-L520

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise

theorem append_measurable {d : ℕ} (x : Fin d → ℝ) : Measurable (append x) := by sorry
