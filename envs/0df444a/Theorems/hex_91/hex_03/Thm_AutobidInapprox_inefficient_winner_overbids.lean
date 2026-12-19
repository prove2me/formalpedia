-- Prove2me | Theorems.hex_91.hex_03.Thm_AutobidInapprox_inefficient_winner_overbids
-- name    : AutobidInapprox.inefficient_winner_overbids
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:32:06.15704+00:00
-- url     : https://prove2.me/theorems/910352fc-bab3-516b-8228-223c3cde29fc
-- title:
--   Only overbidding autobidders win inefficiently: $x_{ij}>0\Rightarrow v^\star_j\le m_iv_{ij}$
-- statement:
--   This structural lemma identifies which autobidders can cause the welfare loss bounded in Proposition 2.6.
--
--   Let $N$ be a finite nonempty set of autobidders and $S$ a finite set of items, with nonnegative values $v_{ij}\ge0$, and let $v^\star_j=\max_{i'}v_{i'j}$. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1). Then:
--
--   1. every autobidder winning a positive share of an item bids at least that item's top value:
--   $$
--   x_{ij}>0\ \Longrightarrow\ v^\star_j\le m_i\,v_{ij};
--   $$
--   2. consequently, if $x_{ij}>0$ and $v_{ij}<v^\star_j$ (an inefficiently sold share), then $v_{ij}>0$ and $m_i>1$. More precisely, $m_i\ge v^\star_j/v_{ij}$.
--
--   So only autobidders that bid strictly above their value ($m_i>1$) can win shares inefficiently. An equilibrium in which every multiplier equals $1$ is therefore welfare-optimal. The inequality in item 1 also yields the bound $v^\star_j\le Mv_{ij}$ used in the cap-dependent price-of-anarchy bound $2-1/M$.
--
--   **Formalization Note** No reserve-price assumption is needed: the argument only uses the top-bid condition and $m_{i'}\ge1$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), as used in the proof of Proposition 2.6 (Section A.1, p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Only overbidding autobidders win inefficiently** (Definition 2.1, arXiv:2602.09110v1, p. 8,
as used in the proof of Proposition 2.6, Section A.1, p. 26). In an autobidding equilibrium `(m, x)`
of an instance with nonnegative values, every autobidder receiving a positive share of item `j`
satisfies `max_{i'} v_{i'j} ≤ m_i v_{ij}`. Consequently, if such an autobidder's value is strictly
below the item's top value, then its value is positive, `m_i ≥ max_{i'} v_{i'j} / v_{ij}`, and its
multiplier is strictly larger than `1`. -/
theorem inefficient_winner_overbids {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) :
    (∀ i j, 0 < x i j →
      Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) ≤ m i * I.val i j) ∧
    (∀ i j, 0 < x i j →
      I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) →
      0 < I.val i j ∧ 1 < m i) := by
  sorry

end AutobidInapprox
