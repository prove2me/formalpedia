-- Prove2me | Theorems.hex_a0.hex_f6.Thm_AutobidInapprox_welfare_loss_le_revenue_spread_tight
-- name    : AutobidInapprox.welfare_loss_le_revenue_spread_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:51:01.424241+00:00
-- url     : https://prove2.me/theorems/a0f6c4d6-2d0f-5cc2-95ce-f0271fdd054c
-- title:
--   The loss–revenue bound $\kappa(\mathrm{OPT}-\mathrm{Wel})\le(\kappa-1)\mathrm{Rev}$ is tight
-- statement:
--   For all real numbers $1\le\kappa\le M$, there is an instance with two autobidders, two items, nonnegative values, no reserve prices, and multiplier cap $M$, together with an autobidding equilibrium $(m,x)$ (Definition 2.1), such that:
--
--   1. the multipliers have spread at most $\kappa$: $m_i\le\kappa\,m_{i'}$ for all $i,i'$;
--   2. the equilibrium welfare is $\mathrm{Wel}(x)=1$;
--   3. the revenue is $\mathrm{Rev}(m,x)=1$;
--   4. the optimal welfare is $\sup_{x^*}\mathrm{Wel}(x^*)=2-1/\kappa$.
--
--   Consequently
--
--   $$
--   \kappa\Bigl(\sup_{x^*}\mathrm{Wel}(x^*)-\mathrm{Wel}(x)\Bigr)=\kappa-1=(\kappa-1)\,\mathrm{Rev}(m,x).
--   $$
--
--   Every equilibrium with multiplier spread at most $\kappa$ satisfies $\kappa(\mathrm{OPT}-\mathrm{Wel})\le(\kappa-1)\mathrm{Rev}$. This example shows that this bound, a refinement of the accounting in the proof of Proposition 2.6, holds with equality for every spread $\kappa$ and every cap $M\ge\kappa$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Section 2 (revenue, p. 7), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The loss–revenue bound `κ (OPT − Wel) ≤ (κ − 1) Rev` is tight** (Definition 2.1, Section 2,
p. 7-8, and the accounting of Proposition 2.6, arXiv:2602.09110v1, p. 9 and Section A.1, p. 26). For
all `1 ≤ κ ≤ M` there is a plain instance with two autobidders, two items, nonnegative values and
multiplier cap `M`, having an autobidding equilibrium with multiplier spread at most `κ`, welfare `1`,
revenue `1` and optimal welfare `2 − 1/κ`; thus `κ · (OPT − Wel) = (κ − 1) · Rev`. -/
theorem welfare_loss_le_revenue_spread_tight (M κ : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧ (∀ i i', m i ≤ κ * m i') ∧
      I.welfare x = 1 ∧ I.revenue m x = 1 ∧ I.optAllocWelfare = 2 - 1 / κ := by
  sorry

end AutobidInapprox
