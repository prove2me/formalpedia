-- Prove2me | Theorems.hex_88.hex_8f.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_revenue_sharp
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_revenue_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:50:56.133219+00:00
-- url     : https://prove2.me/theorems/888f8bda-eb23-5af5-a9ab-ed96da97a941
-- title:
--   Sequence version: $\mathrm{OPT}-\mathrm{SeqWel}\le$ inefficient revenue is sharp as $M\to\infty$
-- statement:
--   This is the sequence version of the sharpness of the inefficient-revenue welfare-loss bound.
--
--   Fix a cap $M>1$ and a horizon $T\ge1$. There is a valid instance without reserve prices, with two autobidders and two items, together with a second-price sequence of length $T$ that satisfies the exact ($\beta=0$) time-average RoS constraints. Write $\mathrm{hp}_{t,ij}=\max_{i'\ne i}m_{t,i'}v_{i'j}$ for the highest competing bid. In this sequence,
--
--   $$
--   \frac1T\sum_{t=1}^T\sum_{(i,j)\,:\,v_{ij}<\max_{i'}v_{i'j}}x_{t,ij}\,\mathrm{hp}_{t,ij}=1,\qquad \mathrm{OPT}-\mathrm{SeqWel}=1-\frac1M.
--   $$
--
--   Hence the bound $\mathrm{OPT}-\mathrm{SeqWel}\le\frac1T\sum_t\sum_{(i,j)\text{ inefficient}}x_{t,ij}\mathrm{hp}_{t,ij}$ admits no constant factor below $1$ that is uniform in $M$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (p. 18) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The inefficient-revenue welfare-loss bound for second-price sequences is asymptotically
sharp** (Definition 4.1, p. 18, and the argument of Proposition 2.6, p. 9, with its proof in
Section A.1, p. 26, of arXiv:2602.09110v1). For every cap `M > 1` and horizon `T ≥ 1` there is a
valid no-reserve instance with two autobidders and two items and a second-price sequence of length
`T` satisfying the exact (`β = 0`) time-average RoS constraints, whose time-averaged revenue on
inefficiently allocated (bidder, item) pairs is `1` while `OPT - SeqWel = 1 - 1/M`. -/
theorem seq_welfare_loss_le_inefficient_revenue_sharp (M : ℝ) (hM1 : 1 < M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j,
        (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x t i j * I.highestOther (m t) i j else 0) = 1 ∧
      I.optAllocWelfare - I.seqWelfare T x = 1 - 1 / M := by
  sorry

end AutobidInapprox
