-- Prove2me | Theorems.hex_5b.hex_0e.Thm_RetailerLedMarketplaces_CapacityAllocation_optimal_response_equilibrium
-- name    : RetailerLedMarketplaces.CapacityAllocation.optimal_response_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:19:54.783413+00:00
-- url     : https://prove2.me/theorems/5b0ebc8f-19d7-5f7f-a70c-a6e359e395e9
-- title:
--   Optimal assortment responses exist at every history and yield a sequential equilibrium
-- statement:
--   Fix a fee $f\in[0,1]$, cost $c\ge0$, a steering share $\lambda\ge\tfrac12$ (Assumption 1), a product law $\mu$ with a density on $[c,\infty)$ and a capacity $k$. Then:
--
--   1. at every measurable seller-entry history $E\subseteq[c,\infty)$ the monopolist has an optimal assortment response: a measurable $A\subseteq[c,\infty)$ with $\mu(A)\le k$ whose total profit $\Pi(E,A)$ is at least $\Pi(E,B)$ for every measurable $B\subseteq[c,\infty)$ with $\mu(B)\le k$;
--   2. if $A$ is an optimal response to the Lemma 1 entry set $E^*$ (third parties enter exactly the viable markets $v(1-f)\ge c$, none when $f=1$), then $(E^*,A)$ is the outcome of a sequential equilibrium. Here the pricing strategies of Proposition 1 are optimal at every quote, the retailer's assortment plan is optimal at every measurable entry history (on and off the path), and no third-party seller gains by unilaterally changing her entry decision given the retailer's response to the changed history.
--
--   The result reduces subgame perfection of the whole entry stage to optimality of the retailer's capacity allocation at the equilibrium entry set, which is what Proposition 2 characterizes. Off-path histories are handled by the bathtub principle, so no mode condition or threshold is assumed.
--
--   **Formalization Note** Optimality is `RetailerOptimal p d k e a` and the equilibrium predicate is `IsEquilibrium p d k (sellerEntry p) a`, from the mission's `Allocation` definition file.
-- source:
--   Hervas-Drane and Shelegia, Retailer-Led Marketplaces, Management Science (2025), doi:10.1287/mnsc.2023.00315, Section 3 (timing: stage 2 entry, subgame perfect equilibrium), Lemma 1 (p. 6) and Appendix A, proof of Proposition 2 (printed pp. 13-15: the monopolist's capacity allocation problem).

import Definitions.hex_29.hex_13.Def_RetailerLedMarketplaces_CapacityAllocation_Allocation

open MeasureTheory Set RetailerMarketplace.Entry
noncomputable section

namespace RetailerLedMarketplaces.CapacityAllocation

/-- Under Assumption 1, the monopolist has an optimal assortment response at every measurable
seller-entry history, and every optimal response to the Lemma 1 entry set is the outcome of a
sequential equilibrium (optimal pricing at every quote, optimal assortments at every history,
and stable seller entry). -/
theorem optimal_response_equilibrium (p : Parameters) (hsteer : 1 / 2 ≤ p.lam)
    (d : ProductLaw p.c) (k : ℝ) :
    (∀ e : Set ℝ, MeasurableSet e → e ⊆ Ici p.c → ∃ a : Set ℝ, RetailerOptimal p d k e a) ∧
    ∀ a : Set ℝ, RetailerOptimal p d k (sellerEntry p) a →
      IsEquilibrium p d k (sellerEntry p) a := by sorry

end RetailerLedMarketplaces.CapacityAllocation
