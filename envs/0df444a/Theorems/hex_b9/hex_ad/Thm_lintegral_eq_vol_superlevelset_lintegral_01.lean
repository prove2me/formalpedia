-- Prove2me | Theorems.hex_b9.hex_ad.Thm_lintegral_eq_vol_superlevelset_lintegral_01
-- name    : lintegral_eq_vol_superlevelset_lintegral_01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:15:27.827583+00:00
-- url     : https://prove2.me/theorems/b9ad694b-ded4-4350-8cb7-5d63c937f0a6
-- title:
--   lintegral eq vol superlevelset lintegral 01: lintegral eq vol superlevelset lintegral 01
-- statement:
--   The lintegral eq vol superlevelset lintegral 01 construction uses the lintegral eq vol superlevelset lintegral 01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L184-L207
-- source:
--   https://github.com/hojonathanho/isoperimetric/blob/29768f8beeaf17295cdf3853d37da35d7e2b0a5f/Isoperimetric/PrekopaLeindler.lean#L184-L207

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic
import Definitions.hex_a0.hex_1d.Def_Isoperimetric_PrekopaLeindler
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise

theorem lintegral_eq_vol_superlevelset_lintegral_01
    {f : ℝ → ENNReal} (hf_bound : f ≤ 1) (hf_measurable : Measurable f)
    : ∫⁻ x, f x = ∫⁻ t in Ioo 0 1, (fun t ↦ volume {x | ENNReal.ofReal t ≤ f x}) t := by sorry
