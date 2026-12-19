-- Prove2me | Theorems.hex_56.hex_b4.Thm_CarbonPricingTraffic_section_7_centered_identifiability
-- name    : CarbonPricingTraffic.section_7_centered_identifiability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:44:32.322956+00:00
-- url     : https://prove2.me/theorems/56b4823b-39f2-5c25-8758-7bc413b768c4
-- title:
--   Identifiability of emission factors via within-commodity centering
-- statement:
--   **Identifiability of emission factors reduces to their within-commodity centered versions.**
--
--   Consider a traffic network with commodities $i$ and finite nonempty path sets $P_i$, and $J$ pollutants with constant emission factors $g_{j,(i,p)}$. Center each factor within each commodity:
--   $$h_{j,(i,p)}=g_{j,(i,p)}-\frac{1}{|P_i|}\sum_{q\in P_i}g_{j,(i,q)} .$$
--   Suppose that for some $\gamma\in\mathbb R$ the centered factors satisfy
--   $$\gamma\,\|v\|\le\Bigl\|\sum_jv_jh_j\Bigr\|\qquad\text{for all }v\in\mathbb R^J .$$
--   Then the emission factors are $\gamma$-identifiable: for every $v\in\mathbb R^J$ and every vector of per-commodity constants $\theta\in\mathbb R^I$,
--   $$\gamma\,\|v\|\le\Bigl(\sum_{i,p}\Bigl(\sum_jv_jg_{j,(i,p)}-\theta_i\Bigr)^2\Bigr)^{1/2}.$$
--
--   The hypothesis is a lower bound on the Gram matrix of the centered factors: one may take $\gamma^2$ to be its smallest eigenvalue. Per-commodity shifts $\theta$ cannot help, because the centered combination $\sum_jv_jh_j$ is orthogonal to every function of the commodity alone. The lemma thus turns the identifiability hypothesis of the interior strong-response criterion into a finite-dimensional linear-algebra condition. For one pollutant it recovers the within-commodity spread.
--
--   **Formalization Note** Norms are Euclidean norms. The hypothesis and the conclusion are stated with explicit square roots of sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Let h_j be the emission factors g_j centered within each commodity. If γ‖v‖ ≤ ‖Σ_j v_j h_j‖ for all v, then γ‖v‖ ≤ ‖Σ_j v_j g_j − θ‖ for all v and all per-commodity constants θ, i.e. the factors are γ-identifiable. -/
theorem section_7_centered_identifiability (N : Inst) {J : Type} [Fintype J] (g0 : J → N.Path → ℝ) (γ : ℝ)
    (hγ : ∀ v : J → ℝ, γ * Real.sqrt (∑ j, v j ^ 2) ≤
      Real.sqrt (∑ ip : N.Path, (∑ j, v j * (g0 j ip -
        (∑ p : N.P ip.1, g0 j ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ))) ^ 2)) :
    ∀ (v : J → ℝ) (θ : N.I → ℝ),
      γ * Real.sqrt (∑ j, v j ^ 2) ≤ Real.sqrt (∑ ip, (∑ j, v j * g0 j ip - θ ip.1) ^ 2) := by sorry

end CarbonPricingTraffic
