-- Prove2me | Theorems.hex_ce.hex_9f.Thm_LL_XiRectFactor1129_xi_rect_factor
-- name    : LL_XiRectFactor1129.xi_rect_factor
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-29T15:52:54.12413+00:00
-- url     : https://prove2.me/theorems/ce9f539f-64c0-5126-bbaf-e07a07569dfa
-- title:
--   The zeros of $\xi$ near the rectangle $[-1,2]\times[0,T]$ factor out with a zero free holomorphic cofactor
-- statement:
--   Let $T\ge14$ and suppose no zero $\rho$ of $\zeta$ with $0<\Re\rho<1$ has $\Im\rho=T$. Then the set $Z$ of zeros $\rho$ of $\zeta$ with $0<\Re\rho<1$, $0<\Im\rho<T$ is finite, and there are an open set $U$ containing $\{s:-1\le\Re s\le2,\ 0\le\Im s\le T\}$ and a function $h$ holomorphic and nowhere zero on $U$ with $\frac{s(s-1)}2\pi^{-s/2}\Gamma(s/2)\zeta(s)=\prod_{\rho\in Z}(s-\rho)^{m(\rho)}h(s)$ for all $s\in U$, $s\ne0,1$, where $m(\rho)$ is the order of vanishing of $\zeta$ at $\rho$.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, book draft Part I, page 73, display 3.62; Titchmarsh, The theory of the Riemann zeta function, section 9.3; Ahlfors, Complex analysis, chapter 5, section 3.2.

import Mathlib

open Complex

namespace LL_XiRectFactor1129
theorem xi_rect_factor {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    ∃ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔
        (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T)) ∧
      ∃ U : Set ℂ, IsOpen U ∧
        (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U) ∧
        ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ s ∈ U, h s ≠ 0) ∧
          ∀ s ∈ U, s ≠ 0 → s ≠ 1 →
            (fun s : ℂ => s * (s - 1) / 2 *
              (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) s =
              (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt riemannZeta ρ) * h s := by sorry
end LL_XiRectFactor1129
