-- Prove2me | Theorems.hex_8f.hex_99.Thm_CarbonPricingTraffic_example_3_2_market_prices
-- name    : CarbonPricingTraffic.example_3_2_market_prices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:39:29.376581+00:00
-- url     : https://prove2.me/theorems/8f99a1da-b129-5d78-b71b-3f2353f050f9
-- title:
--   Example 3.2: market equilibrium prices form the ray $\lambda_1=\lambda_2\ge0$
-- statement:
--   Consider the network of Example 3.2: one commodity with demand $1$, two parallel edges $e_1,e_2$ with zero travel time, and two externality classes with constant factors $g_{e_1}=(1,0)$ and $g_{e_2}=(0,1)$, so that $G_1(x)=x_{e_1}$ and $G_2(x)=x_{e_2}$. The budget $B=(1/2,1/2)$ is Pareto-minimal, and $x=(1/2,1/2)$ is the only feasible flow respecting it. Call $\lambda\in\mathbb R^2$ a market equilibrium price vector if $\lambda\ge0$ and some $x\in\mathrm{WE}(\lambda)$ satisfies $G_j(x)\le B_j$ and $\lambda_j(G_j(x)-B_j)=0$ for $j=1,2$. Then
--
--   1. $\lambda$ is a market equilibrium price vector if and only if $\lambda_1=\lambda_2\ge0$;
--   2. in particular, the set of market equilibrium price vectors is unbounded.
--
--   The example illustrates the multi-class theory of market equilibria. The budget is feasible but not strictly feasible, and the price set is the unbounded ray $\{(t,t):t\ge0\}$. Every point of the ray implements the unique budget-respecting flow, but never strictly (Example 3.2).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 3.2 (p. 13) with market equilibria as in Section 5.3 (pp. 33-34)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Example 3.2: the market equilibrium prices** (Example 3.2, p. 13, of Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, with market equilibria
as in Section 5.3, pp. 33–34, one credit market per class). Two parallel edges with zero travel
time and demand `1`, externality factors `g_{e₁} = (1, 0)` and `g_{e₂} = (0, 1)`, and the
Pareto-minimal budget `B = (1/2, 1/2)`. A price vector `λ` is a market equilibrium price vector,
i.e. `λ ≥ 0` and some `x ∈ WE(λ)` respects `B` with `λ_j (G_j(x) - B_j) = 0` for all `j`, if and
only if `λ₁ = λ₂ ≥ 0`. In particular the set of market equilibrium prices is unbounded. -/
theorem example_3_2_market_prices :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ _ => 0
    let g : Fin 2 → N.Flow → N.Flow :=
      Inst.constExt (fun j (ip : N.Path) => if (ip.2 : Fin 2) = j then 1 else 0)
    {price : Fin 2 → ℝ | (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ g price,
        N.Respects g (fun _ => 1 / 2) x ∧ ∀ j, price j * (Inst.totalExt g j x - 1 / 2) = 0} =
      {price : Fin 2 → ℝ | 0 ≤ price 0 ∧ price 0 = price 1} ∧
    ¬ Bornology.IsBounded {price : Fin 2 → ℝ | (∀ j, 0 ≤ price j) ∧ ∃ x ∈ N.WE τ g price,
        N.Respects g (fun _ => 1 / 2) x ∧ ∀ j, price j * (Inst.totalExt g j x - 1 / 2) = 0} := by sorry

end CarbonPricingTraffic
