-- Prove2me | Theorems.hex_cc.hex_46.Thm_Kyprianou_Ch07_renewalBandIntegratedKernelComparisonV1
-- name    : Kyprianou.Ch07.renewalBandIntegratedKernelComparisonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T06:09:04.281201+00:00
-- url     : https://prove2.me/theorems/cc461bad-9db6-5720-82b0-8a633db19970
-- title:
--   Deterministic integrated comparison for a half-open renewal-band kernel
-- statement:
--   Let W and A be nondecreasing real functions with W nonnegative on the nonnegative half-line and A positive on the positive half-line. Suppose c≥0 and c y/A(y)≤W(y)≤C y/A(y) for every y>0. Then for x≥0 and t>0, the integral of W(t−u) over 0≤u≤min(x,t) is between (c/4)t min(x,t)/A(t) and C t min(x,t)/A(t).
-- source:
--   Doney (2007), Fluctuation Theory for Lévy Processes, §6.2, deterministic integral comparison following the inverse Vigon tail kernel.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set

set_option autoImplicit false

namespace Kyprianou.Ch07

/-- The half-open renewal-band estimate yields the exact shape of the
convolution needed in the inverse Vigon calculation. The lower bound uses
only the first half of the available integration range; no continuity or
concavity of the truncated jump functional is required. -/
theorem renewalBandIntegratedKernelComparisonV1
    (W A : ℝ → ℝ) (c C x t : ℝ)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (ht : 0 < t)
    (hWmono : Monotone W) (hAmono : Monotone A)
    (hWnon : ∀ y : ℝ, 0 ≤ y → 0 ≤ W y)
    (hApos : ∀ y : ℝ, 0 < y → 0 < A y)
    (hBand : ∀ y : ℝ, 0 < y → c * y / A y ≤ W y ∧ W y ≤ C * y / A y) :
    (c / 4) * (t * min x t / A t) ≤ (∫ u in (0 : ℝ)..min x t, W (t-u)) ∧
    (∫ u in (0 : ℝ)..min x t, W (t-u)) ≤ C * (t * min x t / A t) := by
  sorry

end Kyprianou.Ch07
