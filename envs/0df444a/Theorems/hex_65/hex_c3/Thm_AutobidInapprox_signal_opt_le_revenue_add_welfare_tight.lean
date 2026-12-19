-- Prove2me | Theorems.hex_65.hex_c3.Thm_AutobidInapprox_signal_opt_le_revenue_add_welfare_tight
-- name    : AutobidInapprox.signal_opt_le_revenue_add_welfare_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:06:38.602344+00:00
-- url     : https://prove2.me/theorems/65c307c8-391c-5ed5-a06f-abadfe4d37be
-- title:
--   Signals: $\mathrm{OPT}\le\mathrm{Rev}+(1-\gamma)\mathrm{Wel}$ is tight for every $\gamma$
-- statement:
--   This result shows that the inequality $\mathrm{OPT}\le\mathrm{Rev}+(1-\gamma)\,\mathrm{Wel}$ under reserve prices set to approximate signals (Definition 3.16) is tight for every accuracy $\gamma$.
--
--   **Claim.** For every cap $M\ge1$ and every $\gamma\in[0,1]$, there is a valid instance with one autobidder and one item satisfying the following:
--
--   1. the item has value $1$, and the autobidder's signal is $\mathrm{sig}=\gamma$, which is a $\gamma$-approximate signal;
--   2. the multiplier $m=M$ with the item fully allocated to the autobidder is an autobidding equilibrium;
--   3. $\mathrm{Wel}=1$, $\mathrm{Rev}=\gamma$ and $\mathrm{OPT}=1$.
--
--   Consequently
--
--   $$
--   \mathrm{OPT}=\mathrm{Rev}+(1-\gamma)\,\mathrm{Wel}\qquad\text{and}\qquad\gamma\cdot\mathrm{OPT}=\mathrm{Rev}.
--   $$
--
--   So neither the interpolating inequality nor the revenue bound $1/\gamma$ of Balseiro et al. (recalled on p. 17) can be improved. With no competition, the autobidder pays exactly its reserve price.
--
--   **Formalization Note** The instance is over `Fin 1 × Fin 1`, with item reserve $0$ and signal $\gamma$, so the effective reserve is $\max(0,\gamma)=\gamma$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Definition 3.16 (p. 17) and the PoA bounds of Balseiro et al. recalled on pp. 17-18

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **`OPT ≤ Rev + (1 - γ) Wel` is tight under approximate signals** (Definition 3.16, p. 17, and the
bounds of Balseiro et al. recalled on pp. 17-18 of arXiv:2602.09110v1). For every cap `M ≥ 1` and
every `γ ∈ [0, 1]` there is a valid instance with one autobidder and one item, whose reserve price is
a `γ`-approximate signal, and a fully allocated autobidding equilibrium with welfare `1`, revenue
`γ`, and optimal welfare `1`; so `OPT = Rev + (1 - γ) Wel` and also `γ · OPT = Rev`. -/
theorem signal_opt_le_revenue_add_welfare_tight (M γ : ℝ) (hM : 1 ≤ M) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) :
    ∃ (I : Instance (Fin 1) (Fin 1)) (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ),
      I.M = M ∧ I.Valid ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧ (∀ j, ∑ i, x i j = 1) ∧
      I.welfare x = 1 ∧ I.revenue m x = γ ∧ I.optAllocWelfare = 1 ∧
      I.optAllocWelfare = I.revenue m x + (1 - γ) * I.welfare x := by
  sorry

end AutobidInapprox
