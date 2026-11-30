-- Prove2me | Theorems.hex_d6.hex_39.Thm_lintegral_fix_lintegral_eq_lintegral
-- name    : lintegral_fix_lintegral_eq_lintegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:15:48.840127+00:00
-- url     : https://prove2.me/theorems/d639718d-dce5-4353-bfa8-f7c40475cd80
-- title:
--   lintegral fix lintegral eq lintegral: lintegral fix lintegral eq lintegral
-- statement:
--   The lintegral fix lintegral eq lintegral construction uses the lintegral fix lintegral eq lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L565-L602
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L565-L602

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise

theorem lintegral_fix_lintegral_eq_lintegral
    {d : ℕ} {f : (Fin (d + 2) → ℝ) → ENNReal} (hf_measurable : Measurable f) :
    ∫⁻ (x : Fin (d + 1) → ℝ), ∫⁻ (t : Fin 1 → ℝ), (fix f x) t
    = ∫⁻ (x : Fin (d + 2) → ℝ), f x := by sorry
