-- Prove2me | Theorems.hex_5e.hex_ca.Thm_AutobidInapprox_approx_poa_multiplier_spread_tight
-- name    : AutobidInapprox.approx_poa_multiplier_spread_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:44:06.489559+00:00
-- url     : https://prove2.me/theorems/5eca16b1-241b-55ff-a32b-a08b9d0b467b
-- title:
--   The approximate spread bound is attained for every $\kappa\le M$
-- statement:
--   For all real numbers $1\le\kappa\le M$ and $0\le\beta<1$, there is an instance with two autobidders, two items, nonnegative values, no reserve prices, and multiplier cap $M$, with the following properties. It has a $\beta$-approximate autobidding equilibrium $(m,x)$ (Definition 2.5) and an allocation $y$ such that:
--
--   1. the multipliers have spread at most $\kappa$: $m_i\le\kappa\,m_{i'}$ for all $i,i'$;
--   2. $\mathrm{Wel}(x)=(1-\beta)\kappa$;
--   3. $\mathrm{Wel}(y)=(2-\beta)\kappa-(1-\beta)$.
--
--   Consequently
--
--   $$
--   (1-\beta)\kappa\,\mathrm{Wel}(y)=\bigl((2-\beta)\kappa-(1-\beta)\bigr)\mathrm{Wel}(x).
--   $$
--
--   The instance has values $v_1=(1-\beta,\;(1-\beta)(\kappa-1))$ and $v_2=(\kappa,\;0)$, and multipliers $m=(\kappa,1)$. Autobidder 1 wins both items in $x$; in $y$ the items are swapped.
--
--   Every $\beta$-approximate equilibrium with multiplier spread at most $\kappa$ satisfies $(1-\beta)\kappa\,\mathrm{Wel}(y)\le((2-\beta)\kappa-(1-\beta))\mathrm{Wel}(x)$ for all allocations $y$. This example shows that bound is attained for every spread $\kappa$ and every cap $M\ge\kappa$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9), Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The approximate spread bound is attained for every spread and cap** (Definition 2.5 and the
argument of Proposition 2.6, arXiv:2602.09110v1, pp. 8-9). For all `1 ≤ κ ≤ M` and `β ∈ [0, 1)`
there is a plain instance with two autobidders, two items and multiplier cap `M`, having a
`β`-approximate autobidding equilibrium `(m, x)` with multiplier spread at most `κ` and welfare
`(1 − β) κ`, and an allocation `y` of welfare `(2 − β) κ − (1 − β)`. Thus
`(1 − β) κ · Wel(y) = ((2 − β) κ − (1 − β)) · Wel(x)`, and `approx_poa_multiplier_spread` is tight. -/
theorem approx_poa_multiplier_spread_tight (M κ β : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x y : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧ (∀ i i', m i ≤ κ * m i') ∧
      IsAllocation y ∧ I.welfare x = (1 - β) * κ ∧ I.welfare y = (2 - β) * κ - (1 - β) := by
  sorry

end AutobidInapprox
