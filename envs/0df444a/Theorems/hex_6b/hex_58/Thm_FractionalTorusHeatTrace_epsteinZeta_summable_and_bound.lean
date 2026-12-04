-- Prove2me | Theorems.hex_6b.hex_58.Thm_FractionalTorusHeatTrace_epsteinZeta_summable_and_bound
-- name    : FractionalTorusHeatTrace.epsteinZeta_summable_and_bound
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-03T08:17:14.287183+00:00
-- url     : https://prove2.me/theorems/6b58c34d-efc1-58e5-8e2f-31646f247d39
-- title:
--   Epstein zeta summability, positivity, and uniform tail bound for $s > d$
-- statement:
--   Let $d \ge 1$ and let $L \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice with shortest nonzero vector length $\ell_{\min}(L) = \inf\{\|v\| : v \in L \setminus \{0\}\}$. For $s \in \mathbb{R}$, write $\zeta_L(s) = \sum_{n \in L \setminus \{0\}} \|n\|^{-s}$ for the Epstein zeta function of $L$. For every real $s > d$:
--
--   1. The defining series $\sum_{n \in L \setminus \{0\}} \|n\|^{-s}$ converges unconditionally in $\mathbb{R}$.
--   2. The sum satisfies $\zeta_L(s) > 0$.
--   3. For every $s' \ge s$, the Epstein zeta function satisfies the uniform tail bound
--
--   $$
--   \zeta_L(s') \le \ell_{\min}(L)^{\,s - s'}\,\zeta_L(s).
--   $$
--
--   This foundational convergence and monotonicity estimate controls the high-order coefficients in small-$t$ Epstein-zeta expansions and Gevrey remainder bounds for fractional torus heat traces.
-- source:
--   Epstein 1903, Zur Theorie allgemeiner Zetafunctionen (doi:10.1007/BF01444309); supporting lemma for Open Problem target (Part 4, convergent regimes)

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem epsteinZeta_summable_and_bound
    (d : ℕ) (hd : 1 ≤ d)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : (d : ℝ) < s) :
    Summable (fun n : { n : L // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
      ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-s)) ∧
    0 < epsteinZeta L s ∧
    (∀ s' : ℝ, s ≤ s' →
      epsteinZeta L s' ≤
        shortestNonzeroLength L ^ (s - s') * epsteinZeta L s) := by sorry

end FractionalTorusHeatTrace
