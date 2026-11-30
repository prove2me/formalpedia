-- Prove2me | Theorems.hex_b0.hex_d7.Thm_weighted_amgm
-- name    : weighted_amgm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:15:27.375509+00:00
-- url     : https://prove2.me/theorems/b0d778a8-4baa-4f52-9485-d2ade72caf0a
-- title:
--   weighted amgm: weighted amgm
-- statement:
--   The weighted amgm construction uses the weighted amgm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L210-L222
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L210-L222

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise

theorem weighted_amgm {θ a b : ℝ} (hθ : 0 < θ ∧ θ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    : ((1-θ)^(1-θ) * θ^θ)⁻¹ * a^(1-θ) * b^θ ≤ a + b := by sorry
