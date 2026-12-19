-- Prove2me | Theorems.hex_49.hex_46.Thm_CarbonPricingTraffic_section_1_2_capped_prices_implementable
-- name    : CarbonPricingTraffic.section_1_2_capped_prices_implementable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:03:16.068336+00:00
-- url     : https://prove2.me/theorems/49469b8e-b705-5994-ad39-824240997eba
-- title:
--   Implementability with capped prices: an exact-penalty version of Theorem 3.1
-- statement:
--   This theorem extends the paper's Theorem 3.1 (implementability $\Leftrightarrow$ optimality in an LP) to prices with **upper bounds**. Section 1.2 of the paper cites Bonifaci et al. and Jelinek et al. for this restricted setting, in which every toll is capped by an edge-dependent bound.
--
--   Consider the paper's general model with commodities $i\in I$, demands $d_i$, commodity–path pairs $(i,p)$, travel times $\tau_{i,p}(x)$ and externalities $g_{i,p,j}(x)$ for $j\in J$. Prices $\lambda\in\mathbb R^J$ induce the costs $c^\lambda_{i,p}(x)=\tau_{i,p}(x)+\sum_j\lambda_j g_{i,p,j}(x)$, and $G_j(x)=\sum_{i,p}g_{i,p,j}(x)\,x_{i,p}$ is the total externality of class $j$. Let $\kappa\in\mathbb R^J_{\ge0}$ be given caps. For a feasible flow $u$, the following are equivalent:
--
--   1. there are prices $0\le\lambda_j\le\kappa_j$ ($j\in J$) such that $u$ is a Wardrop equilibrium for $c^\lambda$;
--   2. for every feasible flow $x$,
--   $$
--   \sum_{i,p}\tau_{i,p}(u)\,u_{i,p}\;\le\;\sum_{i,p}\tau_{i,p}(u)\,x_{i,p}+\sum_{j\in J}\kappa_j\,\max\Bigl\{0,\ \sum_{i,p}g_{i,p,j}(u)\,x_{i,p}-G_j(u)\Bigr\}.
--   $$
--
--   Condition 2 says that $u$ minimizes the travel time, with costs frozen at $u$, once the hard budget constraints $\sum_{i,p}g_{i,p,j}(u)x_{i,p}\le G_j(u)$ of the paper's LP (1) are replaced by penalties with rate $\kappa_j$ per unit of excess externality. As $\kappa_j\to\infty$ the penalties become the hard constraints, recovering Theorem 3.1; for $\kappa=0$ the condition says that $u$ is a Wardrop equilibrium of the travel times. The road-pricing settings of the paper ($J=E$ or $J=T$) give the capped-toll problem of Bonifaci et al.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.1 (p. 10) and LP (1), generalized to upper-bounded prices as in Bonifaci et al. [7] and Jelinek et al. [30] (cited in Section 1.2, p. 8)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Implementability with capped prices** (generalization of Theorem 3.1 of Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 10, to the
setting with upper bounds on the prices considered by Bonifaci et al. and Jelinek et al., cited in
Section 1.2, p. 8). Let `cap_j ≥ 0` be an upper bound on the price of externality class `j`. A
feasible flow `u` is a Wardrop equilibrium for `c^λ` with some prices `0 ≤ λ_j ≤ cap_j` if and only
if, for every feasible flow `x`,
`∑ τ_{i,p}(u) u_{i,p} ≤ ∑ τ_{i,p}(u) x_{i,p} + ∑_j cap_j · max(0, ∑ g_{i,p,j}(u) x_{i,p} - G_j(u))`. -/
theorem section_1_2_capped_prices_implementable (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (cap : J → ℝ) (hcap : ∀ j, 0 ≤ cap j)
    (u : N.Flow) (hu : u ∈ N.feasible) :
    (∃ price : J → ℝ, (∀ j, 0 ≤ price j ∧ price j ≤ cap j) ∧
      N.IsWardrop (Inst.pricedCost τ g price) u) ↔
    ∀ x ∈ N.feasible, ∑ ip, τ u ip * u ip ≤
      ∑ ip, τ u ip * x ip + ∑ j, cap j * max 0 (∑ ip, g j u ip * x ip - Inst.totalExt g j u) := by sorry

end CarbonPricingTraffic
