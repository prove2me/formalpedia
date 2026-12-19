-- Prove2me | Theorems.hex_7f.hex_65.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_cap_tight
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_winners_cap_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:31:31.344238+00:00
-- url     : https://prove2.me/theorems/7f652703-b742-58a7-a3c9-23b2fe8fadb2
-- title:
--   Sequences: the inefficient-winners cap bound is tight
-- statement:
--   This result shows that the inefficient-winners bound with multiplier cap $M$ for second-price sequences is tight. That bound reads
--
--   $$
--   M\bigl(\mathrm{OPT}-\overline{\mathrm{Wel}}_T\bigr)\le(M-1)\sum_{i\ \text{inefficient}}\Bigl(\frac1T\sum_{t=1}^T\sum_jx_{t,ij}v_{ij}+\beta\Bigr).
--   $$
--
--   Here an autobidder is *inefficient* if, in some round, it wins a positive fraction of an item for which its value is not the highest.
--
--   **Claim.** For every cap $M\ge1$ and every horizon $T\ge1$ there is a valid instance without reserve prices, with two autobidders and two items, and a second-price sequence of length $T$ satisfying the exact ($\beta=0$) time-average RoS constraints (Definition 4.1), such that
--
--   $$
--   \overline{\mathrm{Wel}}_T=1,\qquad\mathrm{OPT}=2-\tfrac1M,
--   $$
--
--   and the bound above holds with equality.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (p. 18) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The inefficient-winners cap bound for second-price sequences is tight** (Definition 4.1,
p. 18, and the argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). For every cap `M ≥ 1` and horizon `T ≥ 1` there is a valid no-reserve
instance with two autobidders and two items and a second-price sequence of length `T` satisfying
the exact (`β = 0`) time-average RoS constraints, with average welfare `1` and optimal welfare
`2 - 1/M`, for which
`M (OPT - SeqWel) = (M - 1) Σ_{i inefficient} ((1/T) Σ_t Σ_j x_{t,ij} v_{ij} + β)`, where an
autobidder is inefficient if in some round it wins part of an item it does not value most. -/
theorem seq_welfare_loss_le_inefficient_winners_cap_tight (M : ℝ) (hM1 : 1 ≤ M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      I.seqWelfare T x = 1 ∧ I.optAllocWelfare = 2 - 1 / M ∧
      I.M * (I.optAllocWelfare - I.seqWelfare T x) =
        (I.M - 1) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + 0 else 0) := by
  sorry

end AutobidInapprox
