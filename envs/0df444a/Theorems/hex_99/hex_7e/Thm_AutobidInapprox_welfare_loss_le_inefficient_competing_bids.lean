-- Prove2me | Theorems.hex_99.hex_7e.Thm_AutobidInapprox_welfare_loss_le_inefficient_competing_bids
-- name    : AutobidInapprox.welfare_loss_le_inefficient_competing_bids
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:03:07.161821+00:00
-- url     : https://prove2.me/theorems/997e1651-d5f0-5356-a32c-43cd81b4a0ce
-- title:
--   Welfare loss of any allocation is at most the competing bids on its inefficient shares
-- statement:
--   This is the charging inequality at the heart of the price-of-anarchy bound of Proposition 2.6. It is stated here for arbitrary allocations and arbitrary multipliers, with no equilibrium condition.
--
--   Let $N$ be a finite nonempty set of autobidders and $S$ a finite set of items, with nonnegative values $v_{ij}\ge0$. For each item $j$, let $v^\star_j=\max_{i'}v_{i'j}$. Let $m\in\mathbb R^N$ be any multipliers with $m_i\ge1$ for all $i$, and let $x$ be any fractional allocation ($x_{ij}\in[0,1]$ and $\sum_i x_{ij}=1$). Write
--
--   $$
--   b_{ij}=\max_{i'\ne i}m_{i'}v_{i'j}
--   $$
--
--   for the highest bid competing with $i$ on item $j$ (with $b_{ij}=0$ if there is no competitor). Then
--
--   $$
--   \sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\;\le\;\sum_{i\in N}\ \sum_{j:\,v_{ij}<v^\star_j}x_{ij}\,b_{ij}.
--   $$
--
--   When $(m,x)$ is an autobidding equilibrium without reserves, $b_{ij}$ is exactly the price $p_j$ that winner $i$ pays. The right-hand side is then at most the revenue, and the RoS constraints bound the revenue by the welfare, which gives the price of anarchy bound $2$. The point of this formulation is that the charging step itself is purely combinatorial. It applies verbatim to approximate equilibria (Definition 2.5), to every round of a sequence (Definition 4.1), and to any other notion where winners pay the highest competing bid.
--
--   **Formalization Note** $b_{ij}$ is `highestOther m i j`, a `fold max 0` over the other autobidders. `IsAllocation` requires each item to be fully allocated.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The welfare-loss charging inequality behind Proposition 2.6, for arbitrary allocations**
(arXiv:2602.09110v1, Proposition 2.6, p. 9, and its proof in Section A.1, p. 26). For any instance
with nonnegative values, any multipliers `m` with `m_i ≥ 1` for all `i`, and any allocation `x`
(nonnegative shares summing to `1` on every item), the welfare loss `sup_{x*} Wel(x*) - Wel(x)` is at
most `Σ_i Σ_{j : v_{ij} < max_{i'} v_{i'j}} x_{ij} · max_{i' ≠ i} m_{i'} v_{i'j}`, the highest
competing bids on the shares won by autobidders below the item's top value. No equilibrium condition
is used: Proposition 2.6 follows by combining this with the RoS constraints. -/
theorem welfare_loss_le_inefficient_competing_bids {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (hm : ∀ i, 1 ≤ m i)
    (x : N → S → ℝ) (hx : IsAllocation x) :
    I.optAllocWelfare - I.welfare x ≤
      ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0) := by
  sorry

end AutobidInapprox
