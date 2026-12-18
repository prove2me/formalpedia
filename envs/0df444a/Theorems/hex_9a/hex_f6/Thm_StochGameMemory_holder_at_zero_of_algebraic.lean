-- Prove2me | Theorems.hex_9a.hex_f6.Thm_StochGameMemory_holder_at_zero_of_algebraic
-- name    : StochGameMemory.holder_at_zero_of_algebraic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:21:26.570571+00:00
-- url     : https://prove2.me/theorems/9af683ff-4434-5682-97c1-16bce2eeaf8e
-- title:
--   A continuous piecewise-algebraic function converges at $0^+$ at a power rate
-- statement:
--   Let $f:(0,1]\to\mathbb R$ be continuous and bounded, and let $\mathcal Q\subset\mathbb R[x][y]$ be a finite family of polynomials such that for every $x\in(0,1]$ some $Q\in\mathcal Q$ has $Q(x,\cdot)\not\equiv0$ and $Q(x,f(x))=0$. Then there are $L\in\mathbb R$ and constants $\beta,C,x_1>0$ with
--   $$|f(x)-L|\le C\,x^{\beta}\qquad\text{for all }0<x<x_1 .$$
--
--   This is an elementary Newton-polygon substitute for the Puiseux expansion: it yields both the existence of $\lim_{x\to0^+}f(x)$ and a power rate of convergence.
-- source:
--   Hansen, Ibsen-Jensen, Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Section 4, p. 13 (PDF 14): the consequence of the Puiseux expansion of Bewley–Kohlberg [4] that is used in the analysis

import Mathlib

namespace StochGameMemory

/-- A continuous bounded function on `(0, 1]` whose value at every point is a root of a
non-vanishing specialization of one of finitely many polynomials `Q(x, y) ∈ ℝ[x][y]` has a limit
`L` at `0+`, and it converges to `L` at a power rate: `|f(x) − L| ≤ C x^β` for small `x > 0`. -/
theorem holder_at_zero_of_algebraic (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioc 0 1))
    (B : ℝ) (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, |f x| ≤ B)
    (Q : Finset (Polynomial (Polynomial ℝ)))
    (hQ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∃ q ∈ Q, q.map (Polynomial.evalRingHom x) ≠ 0 ∧
      (q.map (Polynomial.evalRingHom x)).eval (f x) = 0) :
    ∃ L β C x₁ : ℝ, 0 < β ∧ 0 < C ∧ 0 < x₁ ∧
      ∀ x : ℝ, 0 < x → x < x₁ → |f x - L| ≤ C * x ^ β := by sorry

end StochGameMemory
