-- Prove2me | Theorems.hex_9d.hex_2b.Thm_CarbonPricingTraffic_section_1_2_credit_scheme_system_optimum
-- name    : CarbonPricingTraffic.section_1_2_credit_scheme_system_optimum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:55:55.954881+00:00
-- url     : https://prove2.me/theorems/9d2bd00e-d3b9-5150-9286-ce68b067a4a7
-- title:
--   A tradable credit scheme implements the system optimum
-- statement:
--   Consider a network with a finite edge set $E$. Edge $e$ has a differentiable travel-time function $t_e$ with derivative $t_e'$, and path $p$ of commodity $i$ has travel time
--   $$\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e),\qquad x_e=\sum_{(i,p):\,e\in p}x_{i,p}.$$
--   Let $x^*\in F$ be a **system optimum**, i.e. a feasible flow minimizing the total travel time $\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}$. Define the marginal-cost tolls $\theta_e=x^*_e\,t'_e(x^*_e)$. Consider the **tradable credit scheme** $(B,\kappa)$ that charges
--   $$\kappa_{i,p}=\sum_{e\in p}\theta_e$$
--   credits for a trip along $p$ and issues the total budget
--   $$B=G(x^*)=\sum_{i,p}\kappa_{i,p}\,x^*_{i,p}.$$
--   Then $(x^*,1)$ is a **market equilibrium** of this scheme:
--
--   1. $x^*$ is a Wardrop equilibrium for the costs $\tau_{i,p}(x)+1\cdot\kappa_{i,p}$;
--   2. $x^*$ respects the budget, $G(x^*)\le B$;
--   3. complementary slackness holds, $1\cdot(G(x^*)-B)=0$.
--
--   If every $t_e$ is nondecreasing on $\mathbb R_{\ge0}$, the charges $\kappa_{i,p}$ and the budget $B$ are nonnegative, so $(B,\kappa)$ is a genuine credit scheme.
--
--   This is the result of Yang and Wang, cited in Section 1.2: credit schemes can be designed so that the market equilibrium attains the social optimum. Replacing tolls by tradable permits loses nothing, since the market clears at a price that reproduces Beckmann's marginal-cost tolls.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Yang and Wang: credit schemes attaining social optimum flows; Beckmann et al. marginal-cost tolls); tradable credit schemes, Section 1, pp. 4-5, and Section 5.3, p. 33

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **A tradable credit scheme can implement the system optimum** (Yang and Wang, as cited in
Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 1.2, p. 8: Yang and Wang "studied whether the credit scheme can be chosen to attain desirable
market-equilibrium flows, such as social optimum flows"; tradable credit schemes and market
equilibria as in Section 1, pp. 4-5, and Section 5.3, p. 33). Let `E` be a finite set of edges,
`uses (i,p) e` say that path `p` of commodity `i` uses `e`, and let every edge have a differentiable
separable travel time `t_e` with derivative `t'_e`. Path travel times are
`τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)` with edge loads `x_e = ∑_{(i,p) uses e} x_{i,p}`. Let `x*` be a
system optimum (it minimizes the total travel time over `F`). Charge `κ_{i,p} = ∑_{e ∈ p} θ_e`
credits for path `p`, where `θ_e = x*_e t'_e(x*_e)` are the marginal-cost tolls, and issue the
budget `B = G(x*) = ∑_{(i,p)} κ_{i,p} x*_{i,p}`. Then `(x*, 1)` is a market equilibrium of the
credit scheme `(B, κ)`: `x*` is a Wardrop equilibrium at credit price `1`, respects the budget, and
satisfies complementary slackness. If every `t_e` is nondecreasing on `ℝ_{≥0}`, the charges and
the budget are nonnegative. -/
theorem section_1_2_credit_scheme_system_optimum (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (xs : N.Flow) (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let θ : E → ℝ := fun e => load xs e * t' e (load xs e)
    let κ : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), θ e
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip ≤ ∑ ip, τ y ip * y ip) →
      N.IsMarketEquilibrium τ κ (N.G1 κ xs) xs 1 ∧
      ((∀ e z, 0 ≤ z → 0 ≤ t' e z) → (∀ ip, 0 ≤ κ ip) ∧ 0 ≤ N.G1 κ xs) := by sorry

end CarbonPricingTraffic
