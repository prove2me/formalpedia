-- Prove2me | Theorems.hex_85.hex_b1.Thm_Kyprianou_Ch08_StageB_large_negative_jump_log_kernel_bound
-- name    : Kyprianou.Ch08.StageB.large_negative_jump_log_kernel_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:36:58.049999+00:00
-- url     : https://prove2.me/theorems/85b12364-7140-5871-9a56-3951ad70ad7a
-- title:
--   Logarithmic integral bound for the negative-jump kernel
-- statement:
--   For b,U at least one, the positive kernel (1-exp(-b*v))/v is integrable on (0,U] and its integral is bounded by 1+log U+log b.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
open scoped Interval
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.large_negative_jump_log_kernel_bound (b U : ℝ) (hb : 1 ≤ b) (hU : 1 ≤ U) :
    IntegrableOn (fun v : ℝ => (1 - Real.exp (-b*v)) / v) (Ioc 0 U) ∧
    (∫ v in Ioc (0 : ℝ) U, (1 - Real.exp (-b*v))/v) ≤
      1 + Real.log U + Real.log b := by sorry
