-- Prove2me | Theorems.hex_b3.hex_e4.Thm_Helfgott_sum_geom_windows_book
-- name    : Helfgott.sum_geom_windows_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T09:52:44.00636+00:00
-- url     : https://prove2.me/theorems/b3e4bb70-e929-5f9d-b974-6bb4f351fa5c
-- title:
--   Geometric summation of window weights
-- statement:
--   Let $S$ be a finite set of complex numbers, $m\ge0$ a weight on it, $\mathrm{idx}\ge0$ an integer window index, and let $Z_0,c,E\ge0$ and $0\le\rho<1$. If every window $k$ carries total weight $\sum_{\mathrm{idx}(u)=k} m(u)\le Z_0+c(k+1)$, then $\sum_{u\in S} m(u)\,E\rho^{\mathrm{idx}(u)}\le E\big(Z_0/(1-\rho)+c/(1-\rho)^2\big)$.
-- source:
--   TernaryGoldbach.Explicit.ZeroSumBound.sum_geom_windows

import Mathlib
open scoped Real

namespace Helfgott

theorem sum_geom_windows_book {S : Finset ℂ} (m : ℂ → ℝ) (_hm : ∀ u ∈ S, 0 ≤ m u) (idx : ℂ → ℕ)
    {Z0 c E ρ : ℝ} (hZ0 : 0 ≤ Z0) (hc : 0 ≤ c) (hE : 0 ≤ E) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => idx u = k), m u ≤ Z0 + c * (k + 1)) :
    ∑ u ∈ S, m u * (E * ρ ^ idx u) ≤ E * (Z0 / (1 - ρ) + c / (1 - ρ) ^ 2) := by sorry

end Helfgott
