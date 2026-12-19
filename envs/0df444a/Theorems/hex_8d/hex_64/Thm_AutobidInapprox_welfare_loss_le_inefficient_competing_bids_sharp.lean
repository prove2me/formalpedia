-- Prove2me | Theorems.hex_8d.hex_64.Thm_AutobidInapprox_welfare_loss_le_inefficient_competing_bids_sharp
-- name    : AutobidInapprox.welfare_loss_le_inefficient_competing_bids_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:13:35.284836+00:00
-- url     : https://prove2.me/theorems/8d649c3d-3b9b-5693-88a3-169268c05036
-- title:
--   $\mathrm{OPT}-\mathrm{Wel}\le$ inefficient competing bids is sharp as $M\to\infty$
-- statement:
--   This result shows that the competing-bids form of the welfare-loss bound is sharp in the limit of a large cap.
--
--   For multipliers $m$ write $\mathrm{hp}_{ij}=\max_{i'\ne i}m_{i'}v_{i'j}$ for the highest competing bid. The bound reads
--
--   $$
--   \mathrm{OPT}-\mathrm{Wel}\le\sum_{(i,j)\,:\,v_{ij}<\max_{i'}v_{i'j}}x_{ij}\,\mathrm{hp}_{ij},
--   $$
--
--   and it holds for any allocation and any multipliers $m_i\ge1$.
--
--   **Claim.** For every cap $M>1$ there is a valid instance without reserve prices, with two autobidders and two items, and an autobidding equilibrium in which
--
--   1. the right-hand side equals $1$;
--   2. $\mathrm{OPT}-\mathrm{Wel}=1-\frac1M$.
--
--   So no constant factor below $1$, uniform in $M$, can be placed in front of the right-hand side, even for equilibria.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The inefficient competing-bids welfare-loss bound is asymptotically sharp** (Definition 2.1,
p. 8, and the argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). For every cap `M > 1` there is a valid no-reserve instance with two
autobidders and two items and an autobidding equilibrium `(m, x)` in which
`Σ_{i,j : v_{ij} < max_{i'} v_{i'j}} x_{ij} · max_{i' ≠ i} m_{i'} v_{i'j} = 1` while
`OPT - Wel = 1 - 1/M`. Hence the bound `OPT - Wel ≤ Σ_{inefficient (i,j)} x_{ij} hp_{ij}` cannot
be improved by any constant factor smaller than `1` that is uniform in `M`. -/
theorem welfare_loss_le_inefficient_competing_bids_sharp (M : ℝ) (hM1 : 1 < M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0) = 1 ∧
      I.optAllocWelfare - I.welfare x = 1 - 1 / M := by
  sorry

end AutobidInapprox
