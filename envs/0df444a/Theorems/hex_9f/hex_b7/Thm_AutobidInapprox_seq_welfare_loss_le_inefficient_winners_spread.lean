-- Prove2me | Theorems.hex_9f.hex_b7.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_spread
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_winners_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:53:50.998744+00:00
-- url     : https://prove2.me/theorems/9fb7f457-94aa-5f7f-a534-890651c8abac
-- title:
--   Sequences with multiplier spread $\kappa$: $\kappa(\mathrm{OPT}-\overline{\mathrm{Wel}}_T)\le(\kappa-1)\sum_{i\in W}(\overline{\mathrm{Wel}}_{T,i}+\beta)$
-- statement:
--   This is the multiplier-spread form of the inefficient-winner welfare-loss bound for autobidding sequences (Definition 4.1).
--
--   Consider an instance with a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$, and let $v^\star_j=\max_{i'}v_{i'j}$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints, whose multipliers in each round are within a factor $\kappa\ge1$ of each other: $m^{(t)}_i\le\kappa\,m^{(t)}_{i'}$ for all $t\in\{1,\dots,T\}$ and all $i,i'$. Call $i$ an **inefficient winner** if $x^{(t)}_{ij}>0$ for some round $t$ and some item $j$ with $v_{ij}<v^\star_j$, and let $W$ be the set of inefficient winners. Then
--
--   $$
--   \kappa\Bigl(\sup_{x^\ast}\mathrm{Wel}(x^\ast)-\frac1T\sum_{t=1}^T\mathrm{Wel}(x^{(t)})\Bigr)\;\le\;(\kappa-1)\sum_{i\in W}\Bigl(\frac1T\sum_{t=1}^T\sum_{j\in S}x^{(t)}_{ij}v_{ij}+\beta\Bigr).
--   $$
--
--   Since all multipliers lie in $[1,M]$, one may always take $\kappa=M$, which recovers the cap version. A learning dynamic whose multipliers stay close to each other in every round loses little welfare.
--
--   **Formalization Note** The spread hypothesis is `∀ t ∈ [1,T], ∀ i i', m t i ≤ κ * m t i'`.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) with Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Multiplier-spread inefficient-winner bound for sequences** (Definition 4.1,
arXiv:2602.09110v1, pp. 18-19, with the accounting of Proposition 2.6, p. 9, and Section A.1,
p. 26). Let `(m^{(t)}, x^{(t)})_{t=1}^T` be a second-price sequence satisfying the `β`-approximate
time-average RoS constraints on an instance with nonnegative values, whose multipliers in every round
are within a factor `κ ≥ 1` of each other (`m^{(t)}_i ≤ κ m^{(t)}_{i'}`). Call `i` an *inefficient
winner* if `x^{(t)}_{ij} > 0` for some round `t ∈ [T]` and item `j` with `v_{ij} < max_{i'} v_{i'j}`.
Then `κ (sup_{x*} Wel(x*) - (1/T) Σ_t Wel(x^{(t)}))` is at most `κ - 1` times the sum, over the
inefficient winners `i`, of `(1/T) Σ_t Σ_j x^{(t)}_{ij} v_{ij} + β`. -/
theorem seq_welfare_loss_le_inefficient_winners_spread {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (κ : ℝ)
    (hκ1 : 1 ≤ κ) (hκ : ∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') :
    κ * (I.optAllocWelfare - I.seqWelfare T x) ≤
      (κ - 1) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + β else 0) := by
  sorry

end AutobidInapprox
