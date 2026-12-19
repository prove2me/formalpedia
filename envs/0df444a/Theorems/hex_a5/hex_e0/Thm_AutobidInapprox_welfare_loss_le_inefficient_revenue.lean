-- Prove2me | Theorems.hex_a5.hex_e0.Thm_AutobidInapprox_welfare_loss_le_inefficient_revenue
-- name    : AutobidInapprox.welfare_loss_le_inefficient_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:58:21.538297+00:00
-- url     : https://prove2.me/theorems/a5e0ce44-02a1-5511-8a45-a5a63a481c43
-- title:
--   Welfare loss is at most the revenue from inefficiently sold item shares
-- statement:
--   This is a sharpening of the price-of-anarchy accounting behind Proposition 2.6.
--
--   Consider an instance without reserve prices, with a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$. For each item $j$, let $v^\star_j=\max_{i'\in N}v_{i'j}$ be its top value. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1), and let $p_{ij}$ be the second price paid by autobidder $i$ for item $j$. Then
--
--   $$
--   \sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\;\le\;\sum_{i\in N}\sum_{j\in S:\;v_{ij}<v^\star_j}x_{ij}\,p_{ij}.
--   $$
--
--   In words, the welfare loss of an equilibrium is covered by the revenue earned on the inefficiently allocated item shares, namely the shares won by an autobidder whose value is below the item's top value. Revenue from items sold to a top-value autobidder plays no role.
--
--   Since every price is nonnegative, the right-hand side is at most the total revenue. The bound therefore implies $\mathrm{OPT}-\mathrm{Wel}(x)\le\mathrm{Rev}(m,x)$, which is the key step of Proposition 2.6. It is strictly stronger whenever some revenue comes from efficiently sold items, and it gives $\mathrm{Wel}(x)=\mathrm{OPT}$ whenever no item share is sold inefficiently.
--
--   **Formalization Note** `OPT` is `optAllocWelfare`, the supremum of welfare over fractional allocations, and $p_{ij}$ is `price m i j`.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss is paid for by the revenue of inefficiently sold items** (a sharpening of
Proposition 2.6, arXiv:2602.09110v1, p. 9, following its proof in Section A.1, p. 26). In an
autobidding equilibrium `(m, x)` of a no-reserve instance with nonnegative values, the welfare loss
`sup_{x*} Wel(x*) - Wel(x)` is at most the revenue collected on the shares `x_{ij}` of items won by
autobidders whose value `v_{ij}` is strictly below the item's top value `max_{i'} v_{i'j}`. -/
theorem welfare_loss_le_inefficient_revenue {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.optAllocWelfare - I.welfare x ≤
      ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.price m i j else 0) := by
  sorry

end AutobidInapprox
