-- Prove2me | Theorems.hex_bb.hex_83.Thm_RetailerLedMarketplaces_CapacityAllocation_profit_decomposition
-- name    : RetailerLedMarketplaces.CapacityAllocation.profit_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:06:51.573867+00:00
-- url     : https://prove2.me/theorems/bb837659-da10-5a86-8d22-74b42149ff16
-- title:
--   Profit decomposition: total profit = empty-assortment profit + integrated entry gain
-- statement:
--   Fix a fee $f\in[0,1]$, a cost $c\ge 0$, a steering share $\lambda\in[\tfrac12,1]$ (Assumption 1) and a product law $\mu$ with a density, concentrated on $[c,\infty)$. Let $E\subseteq[c,\infty)$ be any measurable set of products entered by third-party sellers (a seller-entry history, not necessarily the equilibrium one). For a product $v$ write $\pi_M(v;m,t)$ for the monopolist's actual payoff from the primitive pricing game when he enters ($m$) and the seller enters ($t$), and define the per-product gain from entry
--
--   $$\gamma_E(v)=\begin{cases}\Delta\pi(v)=\pi_M(v;1,1)-\pi_M(v;0,1), & v\in E,\\ \pi_M^{SBM}(v)=v-c, & v\notin E.\end{cases}$$
--
--   Then:
--
--   1. $\gamma_E$ is measurable and $\gamma_E(v)\ge 0$ for every $v\ge c$;
--   2. for every measurable assortment $A\subseteq[c,\infty)$, the profit integrand $v\mapsto\pi_M(v;\mathbf 1_A(v),\mathbf 1_E(v))$ is measurable and nonnegative on $[c,\infty)$, and the total (extended) profit decomposes as
--
--   $$\Pi(E,A)=\Pi(E,\varnothing)+\int_A \gamma_E(v)\,d\mu(v)\qquad\text{in }[0,+\infty].$$
--
--   This is the decomposition behind the capacity-allocation argument in the proof of Proposition 2: the monopolist's problem at any entry history is to choose a set $A$ of mass at most $k$ maximizing the integral of the marginal profitability $\gamma_E$ over $A$. No integrability is needed, since both terms are nonnegative extended integrals.
--
--   **Formalization Note** `totalProfit p d e a` is the lower Lebesgue integral of `ENNReal.ofReal` of the actual payoff `outcomeM`; the gain is written `if v ∈ e then entryGain p v else piSBM p.c v`, the same integrand as `incrementalProfit`.
-- source:
--   Hervas-Drane and Shelegia, Retailer-Led Marketplaces, Management Science (2025), doi:10.1287/mnsc.2023.00315, Appendix A, proof of Proposition 2 (printed pp. 13-14): the monopolist's marginal profitability of entry is pi_M^SBM for non-marketplace products and Delta pi_M^{SBMT-SBT} for marketplace products; the capacity allocation problem allocates capacity by comparing these marginal profitabilities.

import Definitions.hex_29.hex_13.Def_RetailerLedMarketplaces_CapacityAllocation_Allocation

open MeasureTheory Set RetailerMarketplace.Entry
noncomputable section

namespace RetailerLedMarketplaces.CapacityAllocation
attribute [local instance] Classical.propDecidable

/-- Profit decomposition at an arbitrary measurable seller-entry history `e`: the retailer's
per-product gain from entering is measurable and nonnegative, and for every measurable
assortment `a ⊆ [c, ∞)` the total profit equals the profit of the empty assortment plus the
integral of the gain over `a`. -/
theorem profit_decomposition (p : Parameters) (hsteer : 1 / 2 ≤ p.lam) (d : ProductLaw p.c)
    (e : Set ℝ) (he : MeasurableSet e) (hec : e ⊆ Ici p.c) :
    Measurable (fun v => if v ∈ e then entryGain p v else piSBM p.c v) ∧
    (∀ v ∈ Ici p.c, 0 ≤ (if v ∈ e then entryGain p v else piSBM p.c v)) ∧
    ∀ a : Set ℝ, MeasurableSet a → a ⊆ Ici p.c →
      Measurable (fun v => outcomeM p v (decide (v ∈ a)) (decide (v ∈ e))) ∧
      (∀ v ∈ Ici p.c, 0 ≤ outcomeM p v (decide (v ∈ a)) (decide (v ∈ e))) ∧
      totalProfit p d e a = totalProfit p d e ∅ +
        ∫⁻ v in a, ENNReal.ofReal (if v ∈ e then entryGain p v else piSBM p.c v) ∂d.measure := by sorry

end RetailerLedMarketplaces.CapacityAllocation
