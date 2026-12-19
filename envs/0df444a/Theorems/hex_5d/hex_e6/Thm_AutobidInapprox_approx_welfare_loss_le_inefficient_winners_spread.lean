-- Prove2me | Theorems.hex_5d.hex_e6.Thm_AutobidInapprox_approx_welfare_loss_le_inefficient_winners_spread
-- name    : AutobidInapprox.approx_welfare_loss_le_inefficient_winners_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:59:17.086641+00:00
-- url     : https://prove2.me/theorems/5de69f5d-d21f-5738-a281-281799c21f0a
-- title:
--   Approximate equilibria with spread $\kappa$: $(1-\beta)\kappa(\mathrm{OPT}-\mathrm{Wel})\le(\kappa-1+\beta)\mathrm{Wel}_W$
-- statement:
--   This is the multiplier-spread form of the inefficient-winner refinement of Proposition 2.6 for the approximate autobidding equilibria of Definition 2.5.
--
--   Let $N$ be a finite nonempty set of autobidders and $S$ a finite set of items, with nonnegative values $v_{ij}\ge0$, and let $v^\star_j=\max_{i'}v_{i'j}$. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium with $0\le\beta\le1$, whose multipliers are within a factor $\kappa\ge1$ of each other: $m_i\le\kappa\,m_{i'}$ for all $i,i'$. Call $i$ an **inefficient winner** if $x_{ij}>0$ for some item $j$ with $v_{ij}<v^\star_j$, and let $W$ be the set of inefficient winners. Then
--
--   $$
--   (1-\beta)\,\kappa\Bigl(\sup_{x^\ast}\mathrm{Wel}(x^\ast)-\mathrm{Wel}(x)\Bigr)\;\le\;\bigl(\kappa-(1-\beta)\bigr)\sum_{i\in W}\sum_{j\in S}x_{ij}v_{ij}.
--   $$
--
--   Taking $\kappa=M$ recovers the cap version for approximate equilibria, and $\beta=0$ gives the exact bound $\kappa(\mathrm{OPT}-\mathrm{Wel})\le(\kappa-1)\mathrm{Wel}_W$.
--
--   **Formalization Note** Definition 2.5 is `IsApproxEquilibrium β`. Its winner condition reads $(1-\beta)m_{i'}v_{i'j}\le m_iv_{ij}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Multiplier-spread inefficient-winner bound for approximate equilibria** (Definition 2.5,
arXiv:2602.09110v1, p. 9, with the proof of Proposition 2.6 in Section A.1, p. 26). Let `(m, x)` be
a `β`-approximate autobidding equilibrium with `0 ≤ β ≤ 1` on an instance with nonnegative values,
whose multipliers are within a factor `κ ≥ 1` of each other (`m_i ≤ κ m_{i'}`). Call `i` an
*inefficient winner* if `x_{ij} > 0` for some item `j` with `v_{ij} < max_{i'} v_{i'j}`. Then
`(1 - β) κ (sup_{x*} Wel(x*) - Wel(x)) ≤ (κ - (1 - β)) Σ_{i inefficient winner} Σ_j x_{ij} v_{ij}`. -/
theorem approx_welfare_loss_le_inefficient_winners_spread {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (κ : ℝ)
    (hκ1 : 1 ≤ κ) (hκ : ∀ i i', m i ≤ κ * m i') :
    (1 - β) * κ * (I.optAllocWelfare - I.welfare x) ≤
      (κ - (1 - β)) * ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
