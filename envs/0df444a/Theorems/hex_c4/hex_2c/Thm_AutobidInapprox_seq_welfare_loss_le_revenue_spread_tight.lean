-- Prove2me | Theorems.hex_c4.hex_2c.Thm_AutobidInapprox_seq_welfare_loss_le_revenue_spread_tight
-- name    : AutobidInapprox.seq_welfare_loss_le_revenue_spread_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:28:36.904473+00:00
-- url     : https://prove2.me/theorems/c42ca477-7231-5c41-8107-bb629952fc16
-- title:
--   Sequences: $\kappa(\mathrm{OPT}-\overline{\mathrm{Wel}})\le(\kappa-1)\overline{\mathrm{Rev}}$ is tight
-- statement:
--   This result shows that the welfare-loss bound for second-price sequences with parameter $\kappa$,
--
--   $$
--   \kappa\,\bigl(\mathrm{OPT}-\overline{\mathrm{Wel}}_T\bigr)\le(\kappa-1)\,\overline{\mathrm{Rev}}_T,
--   $$
--
--   is tight. Here $\overline{\mathrm{Wel}}_T$ and $\overline{\mathrm{Rev}}_T$ are the time-averaged welfare and revenue of a second-price sequence (Definition 4.1).
--
--   **Claim.** Let $M$ be a cap, $\kappa\in[1,M]$, and $T\ge1$. There is a valid instance without reserve prices, with two autobidders and two items, and a second-price sequence of length $T$ satisfying the exact time-average RoS constraints, with per-round multiplier spread at most $\kappa$ ($m_{t,i}\le\kappa\,m_{t,i'}$), such that
--
--   $$
--   \overline{\mathrm{Wel}}_T=\overline{\mathrm{Rev}}_T=1,\qquad\mathrm{OPT}=2-\tfrac1{\kappa}.
--   $$
--
--   Hence $\kappa(\mathrm{OPT}-\overline{\mathrm{Wel}}_T)=(\kappa-1)\,\overline{\mathrm{Rev}}_T$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (p. 18) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The spread welfare-loss bound for second-price sequences is tight** (Definition 4.1, p. 18,
and the argument of Proposition 2.6, p. 9, of arXiv:2602.09110v1). For every cap `M`, every
`κ ∈ [1, M]` and every horizon `T ≥ 1` there is a valid no-reserve instance with two autobidders and
two items and a second-price sequence of length `T` satisfying the exact time-average RoS
constraints, with per-round multiplier spread at most `κ`, average welfare and revenue `1` and
optimal welfare `2 - 1/κ`, so that `κ (OPT - SeqWel) = (κ - 1) SeqRev`. -/
theorem seq_welfare_loss_le_revenue_spread_tight (M κ : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') ∧
      I.seqWelfare T x = 1 ∧ I.seqRevenue T m x = 1 ∧ I.optAllocWelfare = 2 - 1 / κ ∧
      κ * (I.optAllocWelfare - I.seqWelfare T x) = (κ - 1) * I.seqRevenue T m x := by
  sorry

end AutobidInapprox
