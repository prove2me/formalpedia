-- Prove2me | Theorems.hex_69.hex_a1.Thm_MaynardQuadratic_uniform_relative_error
-- name    : MaynardQuadratic.uniform_relative_error
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T14:12:46.797483+00:00
-- url     : https://prove2.me/theorems/69a19c0f-8843-5ad3-8c88-4ae586ddd7ca
-- title:
--   Uniform quadratic comparison of Maynard’s local factors
-- statement:
--   For a natural number $k$ and prime $p$, let $s_\ell,s'_\ell,r_\ell,r'_\ell$ be complex numbers with strictly positive real parts, for $1\le\ell\le k$. Define
--   $$A_\ell=p^{-1-s_\ell},\quad B_\ell=p^{-1-s'_\ell},\quad C_\ell=p^{-1-s_\ell-s'_\ell},$$
--   $$D_\ell=p^{-1-r_\ell},\quad E_\ell=p^{-1-r'_\ell},\quad F_\ell=p^{-1-r_\ell-r'_\ell}.$$
--   Put
--   $$K=1+\sum_{\ell=1}^k(-A_\ell-B_\ell+C_\ell-D_\ell-E_\ell+F_\ell)$$
--   and
--   $$R=\prod_{\ell=1}^k\frac{(1-A_\ell)(1-B_\ell)(1-D_\ell)(1-E_\ell)}{(1-C_\ell)(1-F_\ell)}.$$
--   Then $R\ne0$ and
--   $$\left\|\frac KR-1\right\|\le
--    36^k\left(56k\,21^k+9k\,7^k+36k^2\,4^k\right)p^{-2}.$$
--
--   The constant is independent of the prime and of the real and imaginary parts of all four frequency families. This proves the finite quadratic comparison behind Maynard's (6.9), not the combinatorial identification of the constrained divisor sum and not a global Euler-product asymptotic.
-- source:
--   James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, the local product and comparison (6.9), p. 9.

import Definitions.hex_76.hex_f5.Def_MaynardQuadraticCore

set_option autoImplicit false

noncomputable section

namespace MaynardQuadratic

theorem uniform_relative_error (k p : ℕ) (hp : p.Prime) (s s' r r' : Fin k → ℂ)
    (hs : ∀ i, 0 < (s i).re) (hs' : ∀ i, 0 < (s' i).re)
    (hr : ∀ i, 0 < (r i).re) (hr' : ∀ i, 0 < (r' i).re) :
    maynardEulerLocalProduct k p s s' r r' ≠ 0 ∧
      ‖maynardLinearLocalSum k p s s' r r' /
          maynardEulerLocalProduct k p s s' r r' - 1‖ ≤
        comparisonConstant k * (p : ℝ) ^ (-2 : ℤ) := by
  sorry
