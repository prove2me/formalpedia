-- Prove2me | Theorems.hex_55.hex_e5.Thm_AutobidInapprox_decision_rho_two_sharp_approx
-- name    : AutobidInapprox.decision_rho_two_sharp_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:37:19.367181+00:00
-- url     : https://prove2.me/theorems/55e548e2-a732-59e9-ab3a-e63ddca3f79e
-- title:
--   The decision version stays non-trivial for every $\rho<2$ under $\beta$-approximate equilibria
-- statement:
--   Section 2 of the paper considers a decision version of welfare maximization: given $\rho$, decide whether some autobidding equilibrium has welfare within the factor $\rho$ of the optimum $\mathrm{OPT}=\sup_{x^*}\mathrm{Wel}(x^*)$. The question is trivial for $\rho\ge2$. Section 4 works with $\beta$-approximate equilibria (Definition 2.5). This theorem shows that a small slack $\beta$ does not make the regime $\rho<2$ trivial.
--
--   For every real $\rho<2$ there are an instance $I$ with two autobidders and two items, nonnegative values and no reserve prices, and a slack $\beta_0>0$, such that for every $\beta\in[0,\beta_0]$:
--
--   1. $I$ has a $\beta$-approximate autobidding equilibrium, and
--   2. no $\beta$-approximate autobidding equilibrium $(m,x)$ of $I$ satisfies $\mathrm{OPT}\le\rho\,\mathrm{Wel}(x)$.
--
--   The witness is the price-of-anarchy instance with values $v_{0\cdot}=(1,\varepsilon)$, $v_{1\cdot}=(0,1)$ and cap $M=2/\varepsilon$, with $\varepsilon=\min\{1,(2-\rho)/4\}$ and $\beta_0=\varepsilon/5$. For $\beta\le\varepsilon/5$ the condition $1+\beta\le(1+\varepsilon)(1-\beta)^2$ holds, so every $\beta$-approximate equilibrium has welfare $1+\varepsilon$, while $\mathrm{OPT}=2>\rho(1+\varepsilon)$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Section 2: Definition 2.5 (p. 9), decision version (p. 9, paragraph after Remark 2.7), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The decision version stays non-trivial below `ρ = 2` for approximate equilibria**
(Section 2, Definition 2.5, decision version after Remark 2.7, and Proposition 2.6,
arXiv:2602.09110v1, pp. 7-9). For every `ρ < 2` there is an instance with two autobidders and two
items, nonnegative values and no reserve prices, and a slack `β₀ > 0`, such that for every
`β ∈ [0, β₀]` the instance has a `β`-approximate autobidding equilibrium but none whose welfare is
within the factor `ρ` of the optimal welfare. -/
theorem decision_rho_two_sharp_approx (ρ : ℝ) (hρ : ρ < 2) :
    ∃ I : Instance (Fin 2) (Fin 2), (∀ i j, 0 ≤ I.val i j) ∧ I.NoReserve ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
        (∃ m x, I.IsApproxEquilibrium β m x) ∧
        ¬ ∃ m x, I.IsApproxEquilibrium β m x ∧ I.optAllocWelfare ≤ ρ * I.welfare x := by
  sorry

end AutobidInapprox
