-- Prove2me | Theorems.hex_7e.hex_51.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_PiApproximation_simultaneous_approximation
-- name    : OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T20:22:02.966275+00:00
-- url     : https://prove2.me/theorems/7e5110fa-d761-5d1b-adce-039e2fc5a873
-- title:
--   Simultaneous approximation to π, …, π^d has least error H^(-1/d+o(1))
-- statement:
--   "The least simultaneous error in approximating $qx,\ldots,qx^d$ by integers with $1\le q\le H$ is $H^{-1/d+o(1)}$." (Scope, lean/docs/382.md.)
--
--   Let $d \ge 1$ be a natural number and $\varepsilon > 0$. Then for all sufficiently large real $H$ both hold: (1) for every integer $q$ with $1 \le q \le H$ and every $p \in \mathbb Z^d$, the maximum over $i = 1,\dots,d$ of $|q\pi^i - p_i|$ (the supremum norm of the vector in `Fin d → ℝ`) is at least $H^{-1/d-\varepsilon}$; and (2) there are such $q$ and $p$ for which that maximum is at most $H^{-1/d+\varepsilon}$.
--
--   Formalization note: this is the statement `CurvePeriods.simultaneous_approximation` with $\xi = \pi$, without the hypotheses that $\xi$ is transcendental and lies in the curve-period field, which are not stated for $\pi$ here; the scope sentence says "including $x=\pi$".
--
--   Source: OpenAI's openai/math, result family 382, comparator challenge `lean/ComparatorChallenges/PiPolynomialApproximation.lean` at commit 0a7d702 (Apache License 2.0), the theorem `PiApproximation.simultaneous_approximation`, published here verbatim apart from its docstring ("The best simultaneous approximation to π, …, π^d with a common denominator at most H has error H^(-1/d + o(1)) after multiplication by the denominator."). No preprint of the family states this result: the eight preprints that [lean/docs/382.md](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) lists were searched in their LaTeX sources and none contains it, so the quotation above, from that Lean scope description, is the only account of it by OpenAI.
-- source:
--   OpenAI Math Release (December 12, 2026), result family 382, Lean scope description https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md (scope: x = pi); comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PiPolynomialApproximation.lean, Apache License 2.0

import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter Polynomial Real

namespace OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation

theorem simultaneous_approximation (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * π ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * π ^ (i.val + 1) - p i‖ ≤ H ^ (-(1 / (d : ℝ)) + ε) := by
  sorry

end OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation
