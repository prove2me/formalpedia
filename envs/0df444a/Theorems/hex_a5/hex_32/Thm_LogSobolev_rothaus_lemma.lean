-- Prove2me | Theorems.hex_a5.hex_32.Thm_LogSobolev_rothaus_lemma
-- name    : LogSobolev.rothaus_lemma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:12:00.278412+00:00
-- url     : https://prove2.me/theorems/a5327708-cbd9-523b-acc5-7cef4443b96b
-- title:
--   Log Sobolev: rothaus lemma
-- statement:
--   The Rothaus lemma: entropy of the two-point distribution is bounded ABOVE.
--
--       For a, b > 0:
--       (a * log a + b * log b) / 2 - (a + b) / 2 * log ((a + b) / 2) ≤ (√a - √b)² / 2
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TwoPoint.lean#L734-L809
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TwoPoint.lean#L734-L809

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev

theorem LogSobolev.rothaus_lemma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a * log a + b * log b) / 2 - (a + b) / 2 * log ((a + b) / 2) ≤
    (sqrt a - sqrt b)^2 / 2 := by sorry
