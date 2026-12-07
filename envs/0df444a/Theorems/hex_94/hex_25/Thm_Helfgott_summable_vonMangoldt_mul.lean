-- Prove2me | Theorems.hex_94.hex_25.Thm_Helfgott_summable_vonMangoldt_mul
-- name    : Helfgott.summable_vonMangoldt_mul
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T13:37:40.40296+00:00
-- url     : https://prove2.me/theorems/9425b4ce-2ff6-5321-9c80-e988e1e22a01
-- title:
--   Summable vonmangoldt mul
-- statement:
--   If a weight eta satisfies |eta(t)| <= C t^k e^{-c t^2} for t >= 0 with c > 0, then the family n -> Lambda(n) eta(n/x) is absolutely summable for x > 0. This is the standard passage from Gaussian decay to a convergent von Mangoldt weighted series.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/Helfgott/Decay.lean:  summable_vonMangoldt_mul

import Mathlib

namespace Helfgott

theorem summable_vonMangoldt_mul {η : ℝ → ℝ} {x C c : ℝ} {k : ℕ} (hx : 0 < x) (hc : 0 < c)
    (hη : ∀ t, 0 ≤ t → |η t| ≤ C * t ^ k * Real.exp (-c * t ^ 2)) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * η (n / x) : ℝ) : ℂ)‖ := by sorry

end Helfgott
