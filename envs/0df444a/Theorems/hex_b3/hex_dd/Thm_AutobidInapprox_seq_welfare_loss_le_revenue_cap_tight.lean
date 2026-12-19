-- Prove2me | Theorems.hex_b3.hex_dd.Thm_AutobidInapprox_seq_welfare_loss_le_revenue_cap_tight
-- name    : AutobidInapprox.seq_welfare_loss_le_revenue_cap_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:28:52.112501+00:00
-- url     : https://prove2.me/theorems/b3ddb870-ba79-5794-b4e0-50ceef958599
-- title:
--   Sequences: $M(\mathrm{OPT}-\overline{\mathrm{Wel}})\le(M-1)\overline{\mathrm{Rev}}$ is tight
-- statement:
--   This result shows that the welfare-loss bound for second-price sequences with parameter $M$,
--
--   $$
--   M\,\bigl(\mathrm{OPT}-\overline{\mathrm{Wel}}_T\bigr)\le(M-1)\,\overline{\mathrm{Rev}}_T,
--   $$
--
--   is tight. Here $\overline{\mathrm{Wel}}_T$ and $\overline{\mathrm{Rev}}_T$ are the time-averaged welfare and revenue of a second-price sequence (Definition 4.1).
--
--   **Claim.** Let $M\ge1$ be a cap and $T\ge1$. There is a valid instance without reserve prices, with two autobidders and two items, and a second-price sequence of length $T$ satisfying the exact time-average RoS constraints, such that
--
--   $$
--   \overline{\mathrm{Wel}}_T=\overline{\mathrm{Rev}}_T=1,\qquad\mathrm{OPT}=2-\tfrac1{M}.
--   $$
--
--   Hence $M(\mathrm{OPT}-\overline{\mathrm{Wel}}_T)=(M-1)\,\overline{\mathrm{Rev}}_T$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (p. 18) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The cap welfare-loss bound for second-price sequences is tight** (Definition 4.1, p. 18,
and the argument of Proposition 2.6, p. 9, of arXiv:2602.09110v1). For every cap `M ≥ 1` and every
horizon `T ≥ 1` there is a valid no-reserve instance with two autobidders and two items and a
second-price sequence of length `T` satisfying the exact time-average RoS constraints, with average
welfare and revenue `1` and optimal welfare `2 - 1/M`, so that `M (OPT - SeqWel) = (M - 1) SeqRev`. -/
theorem seq_welfare_loss_le_revenue_cap_tight (M : ℝ) (hM1 : 1 ≤ M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      I.seqWelfare T x = 1 ∧ I.seqRevenue T m x = 1 ∧ I.optAllocWelfare = 2 - 1 / M ∧
      I.M * (I.optAllocWelfare - I.seqWelfare T x) = (I.M - 1) * I.seqRevenue T m x := by
  sorry

end AutobidInapprox
