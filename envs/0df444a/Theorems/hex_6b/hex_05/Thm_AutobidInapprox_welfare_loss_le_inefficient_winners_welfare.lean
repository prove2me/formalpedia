-- Prove2me | Theorems.hex_6b.hex_05.Thm_AutobidInapprox_welfare_loss_le_inefficient_winners_welfare
-- name    : AutobidInapprox.welfare_loss_le_inefficient_winners_welfare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:05:33.608782+00:00
-- url     : https://prove2.me/theorems/6b05cc89-5e34-51f3-b927-bb01e7e9640b
-- title:
--   Welfare loss is at most the welfare of the inefficient winners
-- statement:
--   This is a refinement of the price-of-anarchy bound of Proposition 2.6. It localizes the welfare loss to the autobidders responsible for it.
--
--   Consider an instance without reserve prices, with a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$. For each item $j$, let $v^\star_j=\max_{i'}v_{i'j}$. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1). Call autobidder $i$ an **inefficient winner** if $x_{ij}>0$ for some item $j$ with $v_{ij}<v^\star_j$, and let $W\subseteq N$ be the set of inefficient winners. Then
--
--   $$
--   \sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\;\le\;\sum_{i\in W}\ \sum_{j\in S}x_{ij}\,v_{ij}.
--   $$
--
--   Proposition 2.6 bounds the welfare loss by the welfare of *all* autobidders, which gives $\mathrm{OPT}\le2\,\mathrm{Wel}(x)$. Here only the autobidders that actually win some item share inefficiently are charged. In particular, $\mathrm{OPT}\le\mathrm{Wel}(x)+\mathrm{Wel}_W(x)$, where $\mathrm{Wel}_W$ is the welfare of the inefficient winners. If there are no inefficient winners, the equilibrium is optimal.
--
--   **Formalization Note** The indicator of being an inefficient winner is written as an `if ∃ j, 0 < x i j ∧ v_{ij} < max_{i'} v_{i'j}` inside the sum over autobidders.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss is at most the welfare of the inefficient winners** (a refinement of
Proposition 2.6, arXiv:2602.09110v1, p. 9, following its proof in Section A.1, p. 26). In an
autobidding equilibrium `(m, x)` of a no-reserve instance with nonnegative values, call an autobidder
`i` an *inefficient winner* if it receives a positive share `x_{ij} > 0` of some item `j` on which
its value `v_{ij}` is strictly below the item's top value `max_{i'} v_{i'j}`. Then
`sup_{x*} Wel(x*) - Wel(x)` is at most the total welfare `Σ_j x_{ij} v_{ij}` accrued by the
inefficient winners. -/
theorem welfare_loss_le_inefficient_winners_welfare {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.optAllocWelfare - I.welfare x ≤
      ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
