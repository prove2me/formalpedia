-- Prove2me | Theorems.hex_d4.hex_ea.Thm_AutobidInapprox_signal_opt_le_revenue_spread_capped_surplus
-- name    : AutobidInapprox.signal_opt_le_revenue_spread_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:55:23.674742+00:00
-- url     : https://prove2.me/theorems/d4ea637d-4177-5095-9c32-f74ca8b73485
-- title:
--   Signals, spread $\kappa$: $(\kappa-\gamma)\mathrm{OPT}\le(2\kappa-1-\gamma\kappa)\mathrm{Rev}+\kappa(1-\gamma)\,\mathrm{cs}$
-- statement:
--   This result gives an equilibrium revenue guarantee under approximate-signal reserves with parameter $\kappa$, refined by the surplus of the autobidders at the multiplier cap.
--
--   **Setting.** Consider an instance with nonnegative values whose reserve prices are $\gamma$-approximate signals with $\gamma\le1$ (Definition 3.16), and assume multipliers with $m_i\le\kappa\,m_{i'}$ for all autobidders $i,i'$. Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) in which every item is fully allocated, and let $p_{ij}$ be the price paid by autobidder $i$ on item $j$.
--
--   **Claim.**
--
--   $$
--   (\kappa-\gamma)\,\sup_{x^*}\mathrm{Wel}(x^*)\le(2\kappa-1-\gamma\kappa)\,\mathrm{Rev}(m,x)+\kappa(1-\gamma)\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij}).
--   $$
--
--   **Consequence.** If the capped autobidders keep no surplus, the revenue is at least $\frac{\kappa-\gamma}{2\kappa-1-\gamma\kappa}\,\mathrm{OPT}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Definition 3.16 (p. 17) and the bounds discussed on pp. 17-18

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue guarantee up to the capped surplus under γ-signal reserves, multiplier spread version**
(Definition 3.16, p. 17, and the bounds discussed on pp. 17-18 of arXiv:2602.09110v1, with the
maximal pacing condition of Definition 2.1, Item 5, p. 8). At an autobidding equilibrium with
γ-approximate signals as reserve prices (`γ ≤ 1`), nonnegative values, every item fully allocated
and multipliers with `m_i ≤ κ m_{i'}` for all `i, i'`, writing `p_{ij}` for the price paid by `i` on item `j`,
`(κ − γ) · sup Wel(x*) ≤ (2κ − 1 − γκ) · Rev(m, x) + κ (1 − γ) Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} − p_{ij})`. -/
theorem signal_opt_le_revenue_spread_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    (κ - γ) * I.optAllocWelfare ≤
      (2 * κ - 1 - γ * κ) * I.revenue m x + κ * (1 - γ) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
