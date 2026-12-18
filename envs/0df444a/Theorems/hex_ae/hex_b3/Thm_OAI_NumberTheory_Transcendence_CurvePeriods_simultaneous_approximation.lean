-- Prove2me | Theorems.hex_ae.hex_b3.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_simultaneous_approximation
-- name    : OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T20:22:15.04569+00:00
-- url     : https://prove2.me/theorems/aeb3e2dd-50f3-5360-a78e-ed30cae0eb69
-- title:
--   Simultaneous approximation to ξ, …, ξ^d for a transcendental real curve period has least error H^(-1/d+o(1))
-- statement:
--   "The least simultaneous error in approximating $qx,\ldots,qx^d$ by integers with $1\le q\le H$ is $H^{-1/d+o(1)}$." (Scope, lean/docs/382.md.)
--
--   Let $\xi$ be a real number that is transcendental over $\mathbb Q$ and lies in `curvePeriodField`, let $d \ge 1$ be a natural number and $\varepsilon > 0$. Then for all sufficiently large real $H$ both hold: (1) for every integer $q$ with $1 \le q \le H$ and every $p \in \mathbb Z^d$, the maximum over $i = 1,\dots,d$ of $|q\xi^i - p_i|$ (the supremum norm of the vector in `Fin d → ℝ`) is at least $H^{-1/d-\varepsilon}$; and (2) there are such $q$ and $p$ for which that maximum is at most $H^{-1/d+\varepsilon}$.
--
--   Formalization note: the scope sentence's "least simultaneous error" is the least value of that maximum over $1 \le q \le H$ and $p \in \mathbb Z^d$; the $o(1)$ in the exponent is expressed by the $\varepsilon$ and "for all sufficiently large $H$".
--
--   Source: OpenAI's openai/math, result family 382, comparator challenge `lean/ComparatorChallenges/CurvePeriodApproximation.lean` at commit 0a7d702 (Apache License 2.0), the theorem `simultaneous_approximation`, published here verbatim apart from its docstring ("The best simultaneous approximation to ξ, …, ξ^d with a common denominator at most H has error H^(-1/d + o(1)) after multiplication by the denominator."). No preprint of the family states this result: the eight preprints that [lean/docs/382.md](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) lists were searched in their LaTeX sources and none contains it, so the quotation above, from that Lean scope description, is the only account of it by OpenAI.
-- source:
--   OpenAI Math Release (December 12, 2026), result family 382, Lean scope description https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md (scope: H^(-1/d+o(1))); comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/CurvePeriodApproximation.lean, Apache License 2.0

import Definitions.hex_12.hex_e0.Def_OAICurvePeriodField

open Filter Polynomial

namespace OAI.NumberTheory.Transcendence.CurvePeriods

theorem simultaneous_approximation (ξ : ℝ) (hξ : (ξ : ℂ) ∈ curvePeriodField)
    (ht : Transcendental ℚ ξ) (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * ξ ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * ξ ^ (i.val + 1) - p i‖ ≤ H ^ (-(1 / (d : ℝ)) + ε) := by
  sorry

end OAI.NumberTheory.Transcendence.CurvePeriods
