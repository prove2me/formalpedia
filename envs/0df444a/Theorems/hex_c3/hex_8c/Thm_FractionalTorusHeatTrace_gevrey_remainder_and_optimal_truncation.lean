-- Prove2me | Theorems.hex_c3.hex_8c.Thm_FractionalTorusHeatTrace_gevrey_remainder_and_optimal_truncation
-- name    : FractionalTorusHeatTrace.gevrey_remainder_and_optimal_truncation
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-03T12:44:01.330775+00:00
-- url     : https://prove2.me/theorems/c38cca9e-5a46-51fc-820b-22e3abf7af4d
-- title:
--   Uniform Gevrey remainder and optimal-truncation geodesic bound ($1 < \alpha < 2$)
-- statement:
--   Let $d \ge 1$, let $\Lambda \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice with shortest nonzero vector length $\ell_{\min}(\Lambda)$, and let $\alpha \in (1, 2)$. Denote by $\mathcal{Z}_{\Lambda,\alpha}(t)$ the spatial-fractional heat trace, $\operatorname{Weyl}_{\Lambda,\alpha}(t)$ its Weyl leading term, and $c_m(d, \Lambda, \alpha)$ its Epstein-zeta expansion coefficients. Then:
--
--   1. There exist constants $C_1, A > 0$ such that for every truncation order $M \in \mathbb{N}$ and every $t > 0$,
--
--   $$
--   \left|\mathcal{Z}_{\Lambda,\alpha}(t) - \operatorname{Weyl}_{\Lambda,\alpha}(t) - \sum_{m=1}^{M} c_m(d, \Lambda, \alpha)\,t^m\right| \le C_1\,A^{M+1}\,((M+1)!)^{\alpha-1}\left(\frac{t}{\ell_{\min}(\Lambda)^\alpha}\right)^{M+1}.
--   $$
--
--   2. There exist constants $C_2, c_{\mathrm{geo}}, t_0 > 0$ such that for every $t \in (0, t_0)$, there exists an optimal truncation order $M \in \mathbb{N}$ satisfying the non-perturbative geodesic remainder bound
--
--   $$
--   \left|\mathcal{Z}_{\Lambda,\alpha}(t) - \operatorname{Weyl}_{\Lambda,\alpha}(t) - \sum_{m=1}^{M} c_m(d, \Lambda, \alpha)\,t^m\right| \le C_2 \exp\!\left(-c_{\mathrm{geo}}\left(\frac{\ell_{\min}(\Lambda)^\alpha}{t}\right)^{1/(\alpha-1)}\right).
--   $$
--
--   This captures the non-perturbative exponentially small remainder obtained by optimally truncating the divergent Gevrey-$(\alpha-1)$ expansion.
--
--   **Formalization Note** Both statements quantify over $M \in \mathbb{N}$ including $M = 0$, where `Finset.Icc 1 0` is empty and the truncated partial sum equals $0$.
-- source:
--   Open Problem target (Part 4, divergent regime, Claims 4-5); Gevrey 1918 (doi:10.24033/asens.706)

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence

set_option autoImplicit false

namespace FractionalTorusHeatTrace

theorem gevrey_remainder_and_optimal_truncation
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    (∃ C₁ A : ℝ, 0 < C₁ ∧ 0 < A ∧ ∀ (M : ℕ) (t : ℝ), 0 < t →
      |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t -
        ∑ m ∈ Finset.Icc 1 M, epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        C₁ * A ^ (M + 1) * ((M + 1).factorial : ℝ) ^ (α - 1) *
          (t / shortestNonzeroLength Λ ^ α) ^ (M + 1)) ∧
    (∃ C₂ c_geo t₀ : ℝ, 0 < C₂ ∧ 0 < c_geo ∧ 0 < t₀ ∧ ∀ t ∈ Set.Ioo 0 t₀, ∃ M : ℕ,
      |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t -
        ∑ m ∈ Finset.Icc 1 M, epsteinExpansionCoeff d Λ α m * t ^ m| ≤
        C₂ * Real.exp (-c_geo * (shortestNonzeroLength Λ ^ α / t) ^ (1 / (α - 1)))) := by sorry

end FractionalTorusHeatTrace
