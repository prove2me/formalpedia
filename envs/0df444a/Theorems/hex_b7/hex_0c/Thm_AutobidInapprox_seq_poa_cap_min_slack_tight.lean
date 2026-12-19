-- Prove2me | Theorems.hex_b7.hex_0c.Thm_AutobidInapprox_seq_poa_cap_min_slack_tight
-- name    : AutobidInapprox.seq_poa_cap_min_slack_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:32:31.317894+00:00
-- url     : https://prove2.me/theorems/b70c750d-a1e1-5a27-8090-04607242448e
-- title:
--   Tightness of $M\cdot OPT\le(2M-1)SeqWel+(M-1)\sum_i\min(\beta,(M-1)W_i)$
-- statement:
--   This theorem shows that the per-bidder capped-slack price-of-anarchy bound for second-price sequences cannot be improved.
--
--   Fix a cap $M\ge1$, a slack $0\le\beta\le1-\frac1M$ and a horizon $T\ge1$. There exist a valid instance $I$ with two autobidders, two items, cap $M$ and no reserve prices, together with a $\beta$-approximate second-price sequence $(m^{(t)},x^{(t)})_{t=1}^T$ (Definition 4.1), such that $\mathrm{SeqWel}=1-\beta$, $\mathrm{OPT}=2-\beta-\frac1M$, and
--   $$M\cdot\mathrm{OPT}=(2M-1)\,\mathrm{SeqWel}+(M-1)\sum_{i}\min\bigl(\beta,(M-1)W_i\bigr),$$
--   where $W_i=\frac1T\sum_t\sum_jx^{(t)}_{ij}v_{ij}$ is the time-average welfare of autobidder $i$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Tightness of the per-bidder capped-slack sequence price-of-anarchy bound** (Definition 4.1,
pp. 18-19, of arXiv:2602.09110v1, with Proposition 2.6, p. 9). For every cap `M ≥ 1`, slack
`0 ≤ β ≤ 1 - 1/M` and horizon `T ≥ 1` there is a valid two-bidder, two-item instance without
reserves and a `β`-approximate second-price sequence for which
`M · OPT = (2M - 1) SeqWel + (M - 1) Σ_i min(β, (M - 1) W_i)`, where `W_i` is the time-average
welfare of autobidder `i`; so `seq_poa_cap_min_slack` cannot be improved. -/
theorem seq_poa_cap_min_slack_tight (M β : ℝ) (hM : 1 ≤ M) (hβ0 : 0 ≤ β) (hβM : β ≤ 1 - 1 / M) (T : ℕ)
    (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T β m x ∧
      I.seqWelfare T x = 1 - β ∧ I.optAllocWelfare = 2 - β - 1 / M ∧
      I.M * I.optAllocWelfare =
        (2 * I.M - 1) * I.seqWelfare T x + (I.M - 1) *
          ∑ i, min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) := by
  sorry

end AutobidInapprox
