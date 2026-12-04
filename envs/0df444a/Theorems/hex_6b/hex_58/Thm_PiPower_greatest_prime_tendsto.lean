-- Prove2me | Theorems.hex_6b.hex_58.Thm_PiPower_greatest_prime_tendsto
-- name    : PiPower.greatest_prime_tendsto
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:10.949559+00:00
-- url     : https://prove2.me/theorems/6b5884dc-6f77-5d32-880c-54db6ade24f9
-- title:
--   The greatest prime factor of good approximation denominators tends to infinity
-- statement:
--   Let $q_k\to\infty$. If for some fixed $\delta>0$ the fractions $p_k/q_k$ eventually approximate $\pi$ with error at most $q_k^{-(1+\delta)}$, the greatest prime factor of $q_k$ tends to infinity.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/Main.lean#L77-L88

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.greatest_prime_tendsto {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq : Tendsto q atTop atTop) {δ : ℝ} (hδ : 0 < δ)
    (happrox : ∀ᶠ k in atTop,
      |Real.pi - (p k : ℝ) / q k| ≤ (q k : ℝ) ^ (-(1 + δ))) :
    Tendsto (fun k => (q k).maxPrimeFac) atTop atTop := by sorry
