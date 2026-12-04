-- Prove2me | Theorems.hex_d9.hex_c1.Thm_positiveDilationPreservesRawLevyInputsV1
-- name    : positiveDilationPreservesRawLevyInputsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:29:40.988989+00:00
-- url     : https://prove2.me/theorems/d9c1b089-3e8a-5635-9590-a0f0dc98d3df
-- title:
--   Positive spatial dilation preserves raw Lévy measure inputs
-- statement:
--   A positive spatial dilation preserves absence of a zero atom and finiteness of the truncated quadratic Lévy integral. The accompanying strict-truncation drift correction is absolutely integrable under the original Lévy measure.
-- source:
--   Lévy–Khintchine spatial scaling; Kyprianou (2006), Exercise 7.4(iv).

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem positiveDilationPreservesRawLevyInputsV1 (ν : Measure ℝ)
    (h0 : ν {0} = 0)
    (hν : (∫⁻ z : ℝ, ENNReal.ofReal (min 1 (z^2)) ∂ν) < ⊤)
    (r : ℝ) (hr : 0 < r) :
    let μ := ν.map (fun z : ℝ => r*z)
    let T (z : ℝ) := if |z| < 1 then z else 0
    μ {0} = 0 ∧ (∫⁻ z : ℝ, ENNReal.ofReal (min 1 (z^2)) ∂μ) < ⊤ ∧
      Integrable (fun z : ℝ => T (r*z)-r*T z) ν := by sorry
