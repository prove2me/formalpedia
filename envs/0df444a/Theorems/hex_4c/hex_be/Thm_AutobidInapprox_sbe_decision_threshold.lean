-- Prove2me | Theorems.hex_4c.hex_be.Thm_AutobidInapprox_sbe_decision_threshold
-- name    : AutobidInapprox.sbe_decision_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:34:16.55421+00:00
-- url     : https://prove2.me/theorems/4cbe090b-036e-5e4d-9a7a-a70553433b86
-- title:
--   Decision version on the price-of-anarchy instance: a $\rho$-approximate equilibrium exists iff $\rho\ge2/(1+\varepsilon)$
-- statement:
--   Section 2 of the paper considers a decision version of welfare maximization: given $\rho\ge1$, decide whether some autobidding equilibrium has welfare within the factor $\rho$ of the optimum $\sup_{x^*}\mathrm{Wel}(x^*)$. By Proposition 2.6 the answer is always *yes* when $\rho\ge2$, so the interesting regime is $\rho<2$.
--
--   Fix $0<\varepsilon\le1$ and consider the price-of-anarchy instance of Proposition 2.6: two autobidders and two items with values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, cap $M=2/\varepsilon$, and no reserve prices. For every real $\rho$,
--
--   $$
--   \exists\,(m,x)\text{ equilibrium with }\ \mathrm{OPT}\le\rho\,\mathrm{Wel}(x)
--   \quad\Longleftrightarrow\quad
--   2\le\rho\,(1+\varepsilon).
--   $$
--
--   The optimal welfare is $\mathrm{OPT}=2$, the instance has an equilibrium, and every equilibrium has welfare exactly $1+\varepsilon$. So on this instance the decision question has answer *yes* exactly when $\rho\ge2/(1+\varepsilon)$. As $\varepsilon\to0$ this threshold tends to $2$, which shows that the bound $\rho\ge2$ for the trivial regime cannot be lowered.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Section 2, decision version (p. 9, paragraph after Remark 2.7), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The decision version on the price-of-anarchy instance** (Section 2, decision version after
Remark 2.7, and Proposition 2.6, arXiv:2602.09110v1, pp. 7-9). For `0 < ε ≤ 1` consider two
autobidders and two items with values `(1, ε)` and `(0, 1)`, cap `M = 2/ε` and no reserve prices.
For every `ρ`, there is an autobidding equilibrium whose welfare is within the factor `ρ` of the
optimal welfare if and only if `2 ≤ ρ (1 + ε)`. -/
theorem sbe_decision_threshold (ε ρ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    (∃ m x, I.IsEquilibrium m x ∧ I.optAllocWelfare ≤ ρ * I.welfare x) ↔ 2 ≤ ρ * (1 + ε) := by
  sorry

end AutobidInapprox
