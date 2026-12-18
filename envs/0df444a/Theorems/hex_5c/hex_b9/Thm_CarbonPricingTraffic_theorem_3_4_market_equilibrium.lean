-- Prove2me | Theorems.hex_5c.hex_b9.Thm_CarbonPricingTraffic_theorem_3_4_market_equilibrium
-- name    : CarbonPricingTraffic.theorem_3_4_market_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:29:28.783637+00:00
-- url     : https://prove2.me/theorems/5cb955d5-b5c8-50f3-a817-44cdabdfaa44
-- title:
--   Theorem 3.4 with complementary slackness (market equilibria for the relaxed budget)
-- statement:
--   Let the travel time function $\tau$ and every externality function $g_j$ ($j\in J$) be continuous on the set $F$ of feasible flows. Let each $g_j$ be $(\alpha_j,\beta_j)$-smooth (Definition 3.1): $\alpha_j>0$, $0\le\beta_j<1$, $g_j\ge0$ on $F$, and
--   $$
--   \langle g_j(x),y\rangle\le\alpha_j\,G_j(y)+\beta_j\,G_j(x)\qquad(x,y\in F),
--   $$
--   where $G_j(x)=\langle g_j(x),x\rangle$. Assume that some feasible flow $y$ strictly respects the budget vector $B$, i.e. $G_j(y)<B_j$ for all $j$. Define the relaxed budget $B'_j:=\frac{\alpha_j}{1-\beta_j}B_j$. Then there are prices $\lambda\in\mathbb R^J_{\ge0}$ and a Wardrop equilibrium $x\in\mathrm{WE}(\lambda)$ such that for every $j\in J$
--   $$
--   G_j(x)\le B'_j\qquad\text{and}\qquad\lambda_j\bigl(G_j(x)-B'_j\bigr)=0 .
--   $$
--
--   Theorem 3.4 shows that the relaxed budget $B'$ is implementable. This statement adds complementary slackness: the implementing prices form a market equilibrium (Section 5.3) for $B'$, so classes whose relaxed budget is not exhausted are not priced.
--
--   **Formalization Note.** Smoothness is `IsSmooth` from Definition 3.1; $G_j$ is `Inst.totalExt g j`.
-- source:
--   Strengthening of Theorem 3.4 (p. 15) of Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, to market equilibria (Section 5.3, pp. 33-34)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Theorem 3.4 with complementary slackness** (strengthening of Theorem 3.4, Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 15, to market
equilibria in the sense of Section 5.3, pp. 33–34). Let `τ` and every `g_j` be continuous on `F`
and let each `g_j` be `(α_j, β_j)`-smooth (Definition 3.1). If a feasible flow `y` strictly
respects `B`, then for the relaxed budget `B'_j = α_j / (1 - β_j) · B_j` there are prices
`λ ≥ 0` and `x ∈ WE(λ)` such that `x` respects `B'` and `λ_j (G_j(x) - B'_j) = 0` for every `j`. -/
theorem theorem_3_4_market_equilibrium (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g : J → N.Flow → N.Flow)
    (hg : ∀ j, ContinuousOn (g j) N.feasible) (α β : J → ℝ)
    (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j)) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.StrictlyRespects g B y) :
    ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ g price,
      N.Respects g (fun j => α j / (1 - β j) * B j) x ∧
      ∀ j, price j * (Inst.totalExt g j x - α j / (1 - β j) * B j) = 0 := by sorry

end CarbonPricingTraffic
