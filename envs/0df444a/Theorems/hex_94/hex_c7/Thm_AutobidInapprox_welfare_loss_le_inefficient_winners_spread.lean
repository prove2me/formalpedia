-- Prove2me | Theorems.hex_94.hex_c7.Thm_AutobidInapprox_welfare_loss_le_inefficient_winners_spread
-- name    : AutobidInapprox.welfare_loss_le_inefficient_winners_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:26:18.636684+00:00
-- url     : https://prove2.me/theorems/94c718b3-bb82-5c0f-b34f-faa77f8a67b9
-- title:
--   $\kappa(\mathrm{OPT}-\mathrm{Wel})\le(\kappa-1)\cdot$ welfare of the inefficient winners (multiplier spread $\kappa$)
-- statement:
--   This result refines the multiplier-spread form of the welfare-loss bound of Proposition 2.6 by charging only the inefficient winners.
--
--   Consider an instance without reserve prices, with a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$, and let $v^\star_j=\max_{i'}v_{i'j}$. Let $(m,x)$ be an autobidding equilibrium whose multipliers are within a factor $\kappa\ge1$ of each other: $m_i\le\kappa\,m_{i'}$ for all $i,i'$. Call $i$ an **inefficient winner** if $x_{ij}>0$ for some item $j$ with $v_{ij}<v^\star_j$, and let $W$ be the set of inefficient winners. Then
--
--   $$
--   \kappa\Bigl(\sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\Bigr)\;\le\;(\kappa-1)\sum_{i\in W}\sum_{j\in S}x_{ij}v_{ij}.
--   $$
--
--   Since all multipliers lie in $[1,M]$, one may always take $\kappa=M$, which recovers the cap version. A smaller spread gives a smaller loss, and identical multipliers ($\kappa=1$) force the equilibrium to be welfare-optimal.
--
--   **Formalization Note** The spread hypothesis is `∀ i i', m i ≤ κ * m i'`.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Multiplier-spread inefficient-winner bound** (a refinement of Proposition 2.6,
arXiv:2602.09110v1, p. 9, following its proof in Section A.1, p. 26). In an autobidding equilibrium
`(m, x)` of a no-reserve instance with nonnegative values whose multipliers are within a factor
`κ ≥ 1` of each other (`m_i ≤ κ m_{i'}` for all `i, i'`), call `i` an *inefficient winner* if
`x_{ij} > 0` for some item `j` with `v_{ij} < max_{i'} v_{i'j}`. Then
`κ (sup_{x*} Wel(x*) - Wel(x)) ≤ (κ - 1) Σ_{i inefficient winner} Σ_j x_{ij} v_{ij}`. -/
theorem welfare_loss_le_inefficient_winners_spread {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (κ : ℝ) (hκ1 : 1 ≤ κ)
    (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * (I.optAllocWelfare - I.welfare x) ≤
      (κ - 1) * ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
