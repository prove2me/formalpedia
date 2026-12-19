-- Prove2me | Theorems.hex_a7.hex_1a.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_min_slack_tight
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_winners_min_slack_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:45:15.028422+00:00
-- url     : https://prove2.me/theorems/a71a4fb5-3b5f-5b65-bf53-284fc2418037
-- title:
--   Tightness of the inefficient-winner capped-slack sequence welfare-loss bound
-- statement:
--   This theorem shows that the welfare-loss bound for second-price sequences that charges only inefficient winners, with capped slack, cannot be improved.
--
--   Fix a cap $M\ge1$, a slack $0\le\beta\le1-\frac1M$ and a horizon $T\ge1$. There exist a valid instance $I$ with two autobidders, two items, cap $M$ and no reserve prices, together with a $\beta$-approximate second-price sequence $(m^{(t)},x^{(t)})_{t=1}^T$ (Definition 4.1), such that $\mathrm{SeqWel}=1-\beta$, $\mathrm{OPT}=2-\beta-\frac1M$, and
--   $$M\bigl(\mathrm{OPT}-\mathrm{SeqWel}\bigr)=(M-1)\sum_{i\in\mathcal I}\Bigl(W_i+\min\bigl(\beta,(M-1)W_i\bigr)\Bigr).$$
--   Here $\mathcal I$ is the set of inefficient winners (bidders that in some round receive a positive fraction of an item they do not value most), and $W_i$ is the time-average welfare of autobidder $i$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Tightness of the inefficient-winner capped-slack welfare-loss bound for sequences**
(Definition 4.1, pp. 18-19, of arXiv:2602.09110v1, with Proposition 2.6, p. 9). For every cap
`M ≥ 1`, slack `0 ≤ β ≤ 1 - 1/M` and horizon `T ≥ 1` there is a valid two-bidder, two-item
instance without reserves and a `β`-approximate second-price sequence for which
`M (OPT - SeqWel) = (M - 1) Σ_{i inefficient} (W_i + min(β, (M - 1) W_i))`; so
`seq_welfare_loss_le_inefficient_winners_min_slack` cannot be improved. -/
theorem seq_welfare_loss_le_inefficient_winners_min_slack_tight (M β : ℝ) (hM : 1 ≤ M) (hβ0 : 0 ≤ β) (hβM : β ≤ 1 - 1 / M) (T : ℕ)
    (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T β m x ∧
      I.seqWelfare T x = 1 - β ∧ I.optAllocWelfare = 2 - β - 1 / M ∧
      I.M * (I.optAllocWelfare - I.seqWelfare T x) =
        (I.M - 1) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j +
            min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j))
          else 0) := by
  sorry

end AutobidInapprox
