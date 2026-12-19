-- Prove2me | Theorems.hex_4b.hex_8c.Thm_AutobidInapprox_decision_rho_two_sharp
-- name    : AutobidInapprox.decision_rho_two_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:36:14.252114+00:00
-- url     : https://prove2.me/theorems/4b8ca2b2-c462-5513-bdfb-b85a20041874
-- title:
--   The decision version is non-trivial for every $\rho<2$
-- statement:
--   Section 2 of the paper considers a decision version of welfare maximization: given $\rho$, decide whether some autobidding equilibrium has welfare within the factor $\rho$ of the optimum $\mathrm{OPT}=\sup_{x^*}\mathrm{Wel}(x^*)$. Proposition 2.6 makes this question trivial when $\rho\ge2$: whenever an equilibrium exists, every equilibrium qualifies.
--
--   This theorem shows that the threshold $2$ is exact. For every real $\rho<2$ there is an instance $I$ with two autobidders and two items, nonnegative values and no reserve prices, such that
--
--   1. $I$ has an autobidding equilibrium, and
--   2. no autobidding equilibrium $(m,x)$ of $I$ satisfies $\mathrm{OPT}\le\rho\,\mathrm{Wel}(x)$.
--
--   The witness is the price-of-anarchy instance with values $v_{0\cdot}=(1,\varepsilon)$, $v_{1\cdot}=(0,1)$ and cap $M=2/\varepsilon$, for $\varepsilon=\min\{1,(2-\rho)/4\}$. Its equilibria all have welfare $1+\varepsilon$ while $\mathrm{OPT}=2$, and $\rho(1+\varepsilon)<2$. So for every $\rho<2$ the decision question has a *no*-instance, while for $\rho\ge2$ every instance with an equilibrium is a *yes*-instance.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Section 2, decision version (p. 9, paragraph after Remark 2.7), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The decision version is non-trivial below `ρ = 2`** (Section 2, decision version after
Remark 2.7, and Proposition 2.6, arXiv:2602.09110v1, pp. 7-9). For every `ρ < 2` there is an
instance with two autobidders and two items, nonnegative values and no reserve prices, which has an
autobidding equilibrium but no equilibrium whose welfare is within the factor `ρ` of the optimal
welfare. Hence the threshold `ρ ≥ 2` of the trivial regime cannot be lowered. -/
theorem decision_rho_two_sharp (ρ : ℝ) (hρ : ρ < 2) :
    ∃ I : Instance (Fin 2) (Fin 2), (∀ i j, 0 ≤ I.val i j) ∧ I.NoReserve ∧
      (∃ m x, I.IsEquilibrium m x) ∧
      ¬ ∃ m x, I.IsEquilibrium m x ∧ I.optAllocWelfare ≤ ρ * I.welfare x := by
  sorry

end AutobidInapprox
