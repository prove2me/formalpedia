-- Prove2me | Theorems.hex_58.hex_8c.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_PiApproximation_polynomial_approximation
-- name    : OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T20:22:08.27895+00:00
-- url     : https://prove2.me/theorems/588c2347-939d-5d75-ba23-71a1aeb8cb00
-- title:
--   Integer polynomials at π have minimum |P(π)| equal to H^(-d+o(1))
-- statement:
--   "For a transcendental real $x$ in $F$, including $x=\pi$, the minimum of $|P(x)|$ over nonzero integer polynomials of degree at most $d\ge1$ and coefficient height at most $H$ is $H^{-d+o(1)}$." (Scope, lean/docs/382.md.)
--
--   Let $d \ge 1$ be a natural number and $\varepsilon > 0$. Then for all sufficiently large real $H$ both hold: (1) every nonzero polynomial $P \in \mathbb Z[X]$ of degree at most $d$ whose largest coefficient in absolute value (`supNorm`) is at most $H$ satisfies $H^{-d-\varepsilon} \le |P(\pi)|$; and (2) some nonzero $P \in \mathbb Z[X]$ of degree at most $d$ and `supNorm` at most $H$ satisfies $|P(\pi)| \le H^{-d+\varepsilon}$.
--
--   Formalization note: this is the statement `CurvePeriods.polynomial_approximation` with $\xi = \pi$, without the hypotheses that $\xi$ is transcendental and lies in the curve-period field, which are not stated for $\pi$ here; the scope sentence says "including $x=\pi$". "Coefficient height at most $H$" is read as the largest absolute value of a coefficient.
--
--   Source: OpenAI's openai/math, result family 382, comparator challenge `lean/ComparatorChallenges/PiPolynomialApproximation.lean` at commit 0a7d702 (Apache License 2.0), the theorem `PiApproximation.polynomial_approximation`, published here verbatim apart from its docstring ("The minimum of |P(π)| for nonzero integer polynomials of degree at most d and coefficient norm at most H is H^(-d + o(1))."). No preprint of the family states this result: the eight preprints that [lean/docs/382.md](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) lists were searched in their LaTeX sources and none contains it, so the quotation above, from that Lean scope description, is the only account of it by OpenAI.
-- source:
--   OpenAI Math Release (December 12, 2026), result family 382, Lean scope description https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md (scope: x = pi); comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PiPolynomialApproximation.lean, Apache License 2.0

import Mathlib.Analysis.Polynomial.Norm

open Filter Polynomial Real

namespace OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation

theorem polynomial_approximation (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → P.supNorm ≤ H →
        H ^ (-(d : ℝ) - ε) ≤ |aeval π P|) ∧
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ d ∧ P.supNorm ≤ H ∧
        |aeval π P| ≤ H ^ (-(d : ℝ) + ε) := by
  sorry

end OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation
