-- Prove2me | Theorems.hex_c6.hex_40.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_min_slack
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_winners_min_slack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:40:32.629177+00:00
-- url     : https://prove2.me/theorems/c640b00e-94f2-5814-a62d-5f0ba0289719
-- title:
--   Sequence welfare loss $\le\frac{M-1}{M}\sum_{i\text{ ineff}}(W_i+\min(\beta,(M-1)W_i))$
-- statement:
--   This bound charges the welfare loss of a second-price sequence (Definition 4.1) only to the inefficient winners, and caps each of their slack terms by their own welfare.
--
--   Let $I$ be an autobidding instance with nonnegative values $v_{ij}\ge0$ and multiplier cap $M$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average return-on-spend constraints. For each autobidder $i$, let
--   $$W_i=\frac1T\sum_{t=1}^T\sum_jx^{(t)}_{ij}v_{ij}$$
--   be its time-average welfare. Call $i$ an *inefficient winner* if in some round $t\le T$ it receives a positive fraction $x^{(t)}_{ij}>0$ of an item $j$ with $v_{ij}<\max_{i'}v_{i'j}$, and let $\mathcal I$ be the set of inefficient winners. Then
--   $$M\bigl(\mathrm{OPT}-\mathrm{SeqWel}\bigr)\;\le\;(M-1)\sum_{i\in\mathcal I}\Bigl(W_i+\min\bigl(\beta,(M-1)W_i\bigr)\Bigr).$$
--
--   This bound implies two earlier ones:
--
--   1. the inefficient-winner bound $M(\mathrm{OPT}-\mathrm{SeqWel})\le(M-1)\sum_{i\in\mathcal I}(W_i+\beta)$;
--   2. the bound $M(\mathrm{OPT}-\mathrm{SeqWel})\le(M-1)\bigl(\mathrm{SeqWel}+\sum_i\min(\beta,(M-1)W_i)\bigr)$, obtained by summing over all bidders.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss of second-price sequences charged to inefficient winners with capped slack**
(Definition 4.1, pp. 18-19, of arXiv:2602.09110v1, with the argument of Proposition 2.6, p. 9,
and its proof in Section A.1, p. 26). For a second-price sequence satisfying the `β`-approximate
time-average RoS constraints on an instance with nonnegative values and cap `M`,
`M (OPT - SeqWel) ≤ (M - 1) Σ_{i inefficient} (W_i + min(β, (M - 1) W_i))`, where `W_i` is the
time-average welfare of autobidder `i` and an autobidder is inefficient if in some round it wins
part of an item it does not value most. This sharpens both
`seq_welfare_loss_le_inefficient_winners_cap` (slack `β` per inefficient winner) and the
per-bidder capped slack bound. -/
theorem seq_welfare_loss_le_inefficient_winners_min_slack {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.M * (I.optAllocWelfare - I.seqWelfare T x) ≤
      (I.M - 1) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j +
          min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j))
        else 0) := by
  sorry

end AutobidInapprox
