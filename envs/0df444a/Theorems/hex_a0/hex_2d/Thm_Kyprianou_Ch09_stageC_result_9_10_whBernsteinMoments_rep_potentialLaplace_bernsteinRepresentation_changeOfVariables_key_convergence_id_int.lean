-- Prove2me | Theorems.hex_a0.hex_2d.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_id_int
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_id_int
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T22:18:40.926423+00:00
-- url     : https://prove2.me/theorems/a02d5dc4-4e1e-55cf-81a4-41d0ab144d41
-- title:
--   KEY-CONV sub-leaf CONV-IDINT: the identity f x = ∫ u^(x-1) dγ at integer points x = n+1, n >= 1
-- statement:
--   KEY-CONV sub-leaf CONV-IDINT: the identity clause of KEY-CONV (Post–Widder convergence leaf of the Bernstein extension build) at integer points. Given a sequence a and a measure γ supported on the closed unit interval [0, 1] whose moments reproduce the sequence, in the sense that $a_k = \int_{[0,1]} u^k \, d\gamma$ for every $k$, one has for every integer $n \geq 1$ that $\int_{(0,1]} u^{(n+1)-1} \, d\gamma = a_n$: at the integer exponent $n$ the real power $u^{(n+1)-1}$ agrees with the ordinary power $u^n$, and the integral over the half-open interval $(0, 1]$ agrees with the integral over $[0, 1]$, because the two differ only by the slice $\{0\}$, where $u^n$ vanishes. The argument is junk-safe: it passes through the Lebesgue (lintegral) form of both integrals, where the $\{0\}$ slice contributes $\gamma(\{0\}) \cdot 0^n = 0$ with no integrability side condition, so no finiteness or complete-monotonicity hypothesis is needed. This closes clause (3) of KEY-CONV at all integers $x = n + 1 \geq 2$; the point $x = 1$ additionally needs $\gamma(\{0\}) = 0$ (sub-leaf CONV-GAMMA0).
--
--   Formalization Note: the exponent is written $((n : \mathbb{R}) + 1) - 1$ to match the integrand $u^{x-1}$ of KEY-CONV at $x = n + 1$ verbatim; the moment hypothesis is the same shape as KEY-CONV's, with the sequence $a$ in place of $k \mapsto f(k+1)$.
-- source:
--   Kyprianou (2006), Chapters 7 and 9 (Theorem 9.10 context); Track A Bernstein extension build (B2 + B3') for N2''' (bernsteinRepresentation), KEY-CONV sub-leaf CONV-IDINT, 2026-12-06.

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_id_int :
  ∀ (a : ℕ → ℝ) (γ : Measure ℝ),
    γ (Set.Icc 0 1)ᶜ = 0 →
    (∀ k : ℕ, a k = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
    ∀ n : ℕ, 1 ≤ n →
      ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((n : ℝ) + 1 - 1) ∂γ = a n := by
  sorry

end Kyprianou.Ch09
