-- Prove2me | Theorems.hex_d0.hex_6f.Thm_AutobidInapprox_approx_welfare_loss_le_revenue_spread_tight
-- name    : AutobidInapprox.approx_welfare_loss_le_revenue_spread_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:53:11.904347+00:00
-- url     : https://prove2.me/theorems/d06fdde9-8d5f-57c5-b7e6-dbf4442fd8cd
-- title:
--   The approximate loss–revenue bound $\kappa(\mathrm{Wel}(y)-\mathrm{Wel}(x))\le(\kappa-1+\beta)\mathrm{Rev}$ is tight
-- statement:
--   For all real numbers $1\le\kappa\le M$ and $0\le\beta<1$, there is an instance with two autobidders, two items, nonnegative values, no reserve prices, and multiplier cap $M$, with a $\beta$-approximate autobidding equilibrium $(m,x)$ (Definition 2.5) and an allocation $y$ such that:
--
--   1. the multipliers have spread at most $\kappa$: $m_i\le\kappa\,m_{i'}$ for all $i,i'$;
--   2. $\mathrm{Wel}(x)=(1-\beta)\kappa$;
--   3. $\mathrm{Wel}(y)=(2-\beta)\kappa-(1-\beta)$;
--   4. $\mathrm{Rev}(m,x)=\kappa$.
--
--   Consequently
--
--   $$
--   \kappa\bigl(\mathrm{Wel}(y)-\mathrm{Wel}(x)\bigr)=\kappa(\kappa-1+\beta)=(\kappa-1+\beta)\,\mathrm{Rev}(m,x).
--   $$
--
--   Every $\beta$-approximate equilibrium without reserves and with spread at most $\kappa$ satisfies $\kappa(\mathrm{Wel}(y)-\mathrm{Wel}(x))\le(\kappa-1+\beta)\mathrm{Rev}(m,x)$. This example shows that bound holds with equality for every spread $\kappa$, cap $M\ge\kappa$, and approximation level $\beta\in[0,1)$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The approximate loss–revenue bound `κ (Wel(y) − Wel(x)) ≤ (κ − 1 + β) Rev` is tight**
(Definition 2.5, arXiv:2602.09110v1, p. 9, and the accounting of Proposition 2.6, p. 9 and Section
A.1, p. 26). For all `1 ≤ κ ≤ M` and `β ∈ [0, 1)` there is a plain instance with two autobidders,
two items and multiplier cap `M`, having a `β`-approximate autobidding equilibrium `(m, x)` with
multiplier spread at most `κ`, welfare `(1 − β) κ` and revenue `κ`, and an allocation `y` of welfare
`(2 − β) κ − (1 − β)`; thus `κ · (Wel(y) − Wel(x)) = (κ − 1 + β) · Rev(m, x)`. -/
theorem approx_welfare_loss_le_revenue_spread_tight (M κ β : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x y : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧ (∀ i i', m i ≤ κ * m i') ∧
      IsAllocation y ∧ I.welfare x = (1 - β) * κ ∧ I.welfare y = (2 - β) * κ - (1 - β) ∧
      I.revenue m x = κ := by
  sorry

end AutobidInapprox
