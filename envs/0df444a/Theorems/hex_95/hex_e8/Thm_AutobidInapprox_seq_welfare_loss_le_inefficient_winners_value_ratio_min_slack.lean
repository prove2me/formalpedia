-- Prove2me | Theorems.hex_95.hex_e8.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_value_ratio_min_slack
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_winners_value_ratio_min_slack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:43:12.988269+00:00
-- url     : https://prove2.me/theorems/95e8c53d-f756-570b-b62b-17cd3be6bb35
-- title:
--   Sequence welfare loss under value ratio $\rho$: inefficient winners with capped slack
-- statement:
--   This is the value ratio $\rho$ form of the bound that charges the welfare loss of a second-price sequence (Definition 4.1) only to inefficient winners, with each slack term capped by the bidder's own welfare.
--
--   Let $I$ be an autobidding instance with nonnegative values $v_{ij}\ge0$ and multiplier cap $M$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average return-on-spend constraints, and suppose that $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$, for some $\rho\ge1$. Let $W_i=\frac1T\sum_t\sum_jx^{(t)}_{ij}v_{ij}$ be the time-average welfare of autobidder $i$, and let $\mathcal I$ be the set of inefficient winners: bidders that in some round receive a positive fraction of an item they do not value most. Then
--   $$\rho\bigl(\mathrm{OPT}-\mathrm{SeqWel}\bigr)\le(\rho-1)\sum_{i\in\mathcal I}\Bigl(W_i+\min\bigl(\beta,(M-1)W_i\bigr)\Bigr).$$
--
--   It sharpens the corresponding bound with slack $\beta$ per inefficient winner.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio welfare loss of second-price sequences charged to inefficient winners with capped
slack** (Definition 4.1, pp. 18-19, of arXiv:2602.09110v1, with the argument of Proposition 2.6,
p. 9). If on every item all positive values are within a factor `ρ ≥ 1` of every other value,
then `ρ (OPT - SeqWel) ≤ (ρ - 1) Σ_{i inefficient} (W_i + min(β, (M - 1) W_i))`, where `W_i` is
the time-average welfare of autobidder `i`. -/
theorem seq_welfare_loss_le_inefficient_winners_value_ratio_min_slack {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (ρ : ℝ)
    (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.seqWelfare T x) ≤
      (ρ - 1) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j +
          min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j))
        else 0) := by
  sorry

end AutobidInapprox
