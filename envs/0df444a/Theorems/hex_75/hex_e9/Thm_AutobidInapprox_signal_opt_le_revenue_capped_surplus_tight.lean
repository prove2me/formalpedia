-- Prove2me | Theorems.hex_75.hex_e9.Thm_AutobidInapprox_signal_opt_le_revenue_capped_surplus_tight
-- name    : AutobidInapprox.signal_opt_le_revenue_capped_surplus_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:40:55.801739+00:00
-- url     : https://prove2.me/theorems/75e9e0bf-a471-5f89-86ad-bf9de2a716a3
-- title:
--   Tightness: $\mathrm{OPT}=(2-\gamma)\,\mathrm{Rev}+(1-\gamma)\,\mathrm{cs}$
-- statement:
--   This result shows that the equilibrium revenue bound $\mathrm{OPT}\le(2-\gamma)\,\mathrm{Rev}+(1-\gamma)\,\mathrm{cs}$ under $\gamma$-approximate signals is tight. Here $\mathrm{cs}$ is the surplus $\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij})$ of the autobidders at the cap.
--
--   **Claim.** For every cap $M\ge1$ and every $\gamma\in[0,1]$ there is a valid instance with the following properties.
--
--   1. It has one autobidder and one item.
--   2. Its reserve prices are $\gamma$-approximate signals.
--   3. It has a fully allocated autobidding equilibrium with the autobidder at the cap.
--   4. In that equilibrium,
--
--   $$
--   \mathrm{Wel}=1,\qquad\mathrm{Rev}=\gamma,\qquad\mathrm{cs}=1-\gamma,\qquad\mathrm{OPT}=1,
--   $$
--
--   and therefore
--
--   $$
--   \mathrm{OPT}=(2-\gamma)\,\mathrm{Rev}+(1-\gamma)\,\mathrm{cs}.
--   $$
--
--   The witness is a single autobidder who values the item at $1$, faces the signal reserve $\gamma$, and bids with multiplier $M$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Definition 3.16 (p. 17) and the revenue/welfare bounds discussed on pp. 17-18

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The bound `OPT ≤ (2 − γ) Rev + (1 − γ) cs` is tight for every `γ ∈ [0, 1]`** (Definition 3.16,
p. 17, and the revenue and welfare bounds discussed on pp. 17-18 of arXiv:2602.09110v1, with
Definition 2.1, Items 4-5, p. 8). For every cap `M ≥ 1` and `γ ∈ [0, 1]` there is a valid instance
with one autobidder and one item and γ-approximate signals as reserve prices, with a fully allocated
autobidding equilibrium at the cap, of welfare `1`, revenue `γ`, capped surplus `1 − γ` and optimal
welfare `1`, so that `OPT = (2 − γ) Rev + (1 − γ) cs`. -/
theorem signal_opt_le_revenue_capped_surplus_tight (M γ : ℝ) (hM : 1 ≤ M) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) :
    ∃ (I : Instance (Fin 1) (Fin 1)) (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ),
      I.M = M ∧ I.Valid ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧ (∀ j, ∑ i, x i j = 1) ∧
      I.welfare x = 1 ∧ I.revenue m x = γ ∧ I.optAllocWelfare = 1 ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 1 - γ ∧
      I.optAllocWelfare =
        (2 - γ) * I.revenue m x + (1 - γ) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
