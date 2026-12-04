-- Prove2me | Theorems.hex_cb.hex_5d.Thm_FractionalTorusHeatTrace_epstein_zeta_critical_regime_alpha_one
-- name    : FractionalTorusHeatTrace.epstein_zeta_critical_regime_alpha_one
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-03T08:16:45.466983+00:00
-- url     : https://prove2.me/theorems/cb5df14c-35fe-571f-b09f-dce6182b0355
-- title:
--   Epstein-zeta expansion at the critical boundary $\alpha = 1$
-- statement:
--   Let $d \ge 1$ and let $\Lambda \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice with shortest nonzero vector length $\ell_{\min}(\Lambda)$. At the critical fractional order $\alpha = 1$, let $c_m(d,\Lambda,1) = \operatorname{vol}(\mathbb{T}^d)\frac{(-1)^m}{m!}2^m\pi^{-d/2}\frac{\Gamma((d+m)/2)}{\Gamma(-m/2)}\zeta_\Lambda(d+m)$ denote the $m$-th Epstein expansion coefficient, $\mathcal{Z}_{\Lambda,1}(t) = \sum_{k \in \Lambda^*} e^{-2\pi t \|k\|}$ the half-Laplacian heat trace, and $\operatorname{Weyl}_{\Lambda,1}(t)$ its Weyl leading term. Then:
--
--   1. For all $t \in \mathbb{R}$ with $|t| < \ell_{\min}(\Lambda)$, the power series $\sum_{m=1}^\infty c_m(d,\Lambda,1)\,t^m$ converges unconditionally in $\mathbb{R}$.
--   2. For all $0 < t < \ell_{\min}(\Lambda)$, the series sums to the exact remainder:
--
--   $$
--   \sum_{m=1}^\infty c_m(d,\Lambda,1)\,t^m = \mathcal{Z}_{\Lambda,1}(t) - \operatorname{Weyl}_{\Lambda,1}(t).
--   $$
--
--   3. For all $t \in \mathbb{R}$ with $|t| > \ell_{\min}(\Lambda)$, the series $\sum_{m=1}^\infty c_m(d,\Lambda,1)\,t^m$ fails to converge unconditionally.
--
--   This isolates the exact finite radius of convergence $\ell_{\min}(\Lambda)$ at the critical boundary $\alpha = 1$.
--
--   **Formalization Note** Uses `HasSum` shifted to `m + 1` to index $m \ge 1$ cleanly without a zero-term branch.
-- source:
--   Open Problem target (Part 4, convergent regimes, α = 1 boundary); Epstein 1903 (doi:10.1007/BF01444309)

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem epstein_zeta_critical_regime_alpha_one
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    (∀ t : ℝ, |t| < shortestNonzeroLength Λ →
      Summable (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))) ∧
    (∀ t : ℝ, 0 < t → t < shortestNonzeroLength Λ →
      HasSum (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))
        (fractionalHeatTrace Λ 1 t - weylLeadingTerm d Λ 1 t)) ∧
    (∀ t : ℝ, shortestNonzeroLength Λ < |t| →
      ¬ Summable (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))) := by sorry

end FractionalTorusHeatTrace
