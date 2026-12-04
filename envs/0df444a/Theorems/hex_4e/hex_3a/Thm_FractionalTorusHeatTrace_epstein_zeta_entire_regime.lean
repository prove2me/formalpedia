-- Prove2me | Theorems.hex_4e.hex_3a.Thm_FractionalTorusHeatTrace_epstein_zeta_entire_regime
-- name    : FractionalTorusHeatTrace.epstein_zeta_entire_regime
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-03T08:16:47.599333+00:00
-- url     : https://prove2.me/theorems/4e3a82b1-73ed-5b3d-baaf-4c612313ea24
-- title:
--   Entire convergent Epstein-zeta expansion for $0 < \alpha < 1$
-- statement:
--   Let $d \ge 1$ and let $\Lambda \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice with Epstein expansion coefficients $c_m(d,\Lambda,\alpha) = \operatorname{vol}(\mathbb{T}^d)\frac{(-1)^m}{m!}2^{m\alpha}\pi^{-d/2}\frac{\Gamma((d+m\alpha)/2)}{\Gamma(-m\alpha/2)}\zeta_\Lambda(d+m\alpha)$, fractional heat trace $\mathcal{Z}_{\Lambda,\alpha}(t)$, and Weyl leading term $\operatorname{Weyl}_{\Lambda,\alpha}(t)$. For every $\alpha \in (0, 1)$:
--
--   1. For every $z \in \mathbb{R}$, the power series $\sum_{m=1}^\infty c_m(d,\Lambda,\alpha)\,z^m$ converges unconditionally in $\mathbb{R}$ (infinite radius of convergence).
--   2. For every $t > 0$, the series sums to the exact remainder:
--
--   $$
--   \sum_{m=1}^\infty c_m(d,\Lambda,\alpha)\,t^m = \mathcal{Z}_{\Lambda,\alpha}(t) - \operatorname{Weyl}_{\Lambda,\alpha}(t).
--   $$
--
--   This establishes the entire convergent regime $0 < \alpha < 1$ of the small-$t$ fractional torus heat-trace expansion.
--
--   **Formalization Note** Uses `HasSum` shifted to `m + 1` to index $m \ge 1$ cleanly without a zero-term branch.
-- source:
--   Open Problem target (Part 4, convergent regimes, 0 < α < 1); Epstein 1903 (doi:10.1007/BF01444309)

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem epstein_zeta_entire_regime
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∀ α : ℝ, 0 < α → α < 1 →
      (∀ z : ℝ, Summable (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * z ^ (m + 1))) ∧
      (∀ t : ℝ, 0 < t →
        HasSum (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))
          (fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t)) := by sorry

end FractionalTorusHeatTrace
