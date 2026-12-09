-- Prove2me | Theorems.hex_73.hex_df.Thm_Noba2021_Bridges_scaleKernelPrimitive
-- name    : Noba2021.Bridges.scaleKernelPrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:49:01.438583+00:00
-- url     : https://prove2.me/theorems/73dfdca7-c314-57e2-a9eb-873bfe40206f
-- title:
--   Unbounded variation scale kernel is the primitive of its truncated integrable derivative
-- statement:
--   Monotonicity ensures integrability even near zero; use the fundamental theorem of calculus after translation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

theorem Noba2021.Bridges.scaleKernelPrimitive (W : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hmon : Monotone W) (hcont : Continuous W)
    (hneg : ∀ t ≤ 0, W t = 0)
    (hD : ∀ t > 0, DifferentiableAt ℝ W t) :
    let f := (Ioc 0 a).indicator (deriv W)
    Measurable f ∧ Integrable f ∧
      ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a,
        W (x-y) = ∫ t in 0..x, f (t-y) := by sorry
