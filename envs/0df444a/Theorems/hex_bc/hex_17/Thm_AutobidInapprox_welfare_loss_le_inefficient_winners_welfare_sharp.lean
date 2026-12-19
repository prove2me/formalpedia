-- Prove2me | Theorems.hex_bc.hex_17.Thm_AutobidInapprox_welfare_loss_le_inefficient_winners_welfare_sharp
-- name    : AutobidInapprox.welfare_loss_le_inefficient_winners_welfare_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:42:41.50114+00:00
-- url     : https://prove2.me/theorems/bc17730b-5093-58d7-9314-4bc43c172ad9
-- title:
--   $\mathrm{OPT}-\mathrm{Wel}\le\mathrm{Wel}_{\mathrm{ineff}}$ is sharp as $M\to\infty$
-- statement:
--   This result shows that the inefficient-winners welfare bound for autobidding equilibria,
--
--   $$
--   \mathrm{OPT}-\mathrm{Wel}\le\sum_{i\ \text{inefficient}}\sum_jx_{ij}v_{ij},
--   $$
--
--   is sharp in the limit of a large multiplier cap. Here an autobidder is *inefficient* if it wins a positive fraction of an item for which its value is not the highest.
--
--   **Claim.** For every cap $M>1$ there is a valid instance without reserve prices, with two autobidders and two items, and an autobidding equilibrium in which
--
--   $$
--   \sum_{i\ \text{inefficient}}\sum_jx_{ij}v_{ij}=1,\qquad\mathrm{OPT}-\mathrm{Wel}=1-\frac1M.
--   $$
--
--   As $M\to\infty$, the welfare loss approaches the bound, so no uniform constant factor below $1$ can be placed in front of the right-hand side.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The inefficient-winners welfare bound is asymptotically sharp** (Definition 2.1, p. 8, and the
argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1). For
every cap `M > 1` there is a valid no-reserve instance with two autobidders and two items and an
autobidding equilibrium in which the inefficient winners (autobidders winning part of an item they
do not value most) collect welfare `1` while the welfare loss `OPT - Wel` is `1 - 1/M`. Hence the
bound `OPT - Wel ≤ Σ_{i inefficient} Σ_j x_{ij} v_{ij}` cannot be improved by any constant factor
smaller than `1` that is uniform in `M`. -/
theorem welfare_loss_le_inefficient_winners_welfare_sharp (M : ℝ) (hM1 : 1 < M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) = 1 ∧
      I.optAllocWelfare - I.welfare x = 1 - 1 / M := by
  sorry

end AutobidInapprox
