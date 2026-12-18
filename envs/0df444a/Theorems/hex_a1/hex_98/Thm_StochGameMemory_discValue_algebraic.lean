-- Prove2me | Theorems.hex_a1.hex_98.Thm_StochGameMemory_discValue_algebraic
-- name    : StochGameMemory.discValue_algebraic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:22:00.483178+00:00
-- url     : https://prove2.me/theorems/a198532e-94f7-5ed3-8fd5-1d51435e7519
-- title:
--   Algebraicity of $v_\lambda(z)$ in $(\lambda,w)$ via Shapley–Snow kernels
-- statement:
--   Let $\Gamma$ be a finite stochastic game with nonempty state and action sets and let $z$ be a state. There is a finite family $\mathcal Q$ of polynomials $Q(\lambda,w)\in\mathbb R[\lambda][w]$ such that for every $\lambda\in(0,1]$ some $Q\in\mathcal Q$ satisfies
--   $$Q(\lambda,\cdot)\not\equiv0\qquad\text{and}\qquad Q(\lambda,v_\lambda(z))=0 .$$
--
--   In other words, the graph of $\lambda\mapsto v_\lambda(z)$ lies in a finite union of real algebraic curves, none of which contains a vertical line through a point of the graph. This is the algebraic fact behind the Bewley–Kohlberg asymptotics.
-- source:
--   Hansen, Ibsen-Jensen, Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Section 4, p. 13 (PDF 14), the algebraic structure of $v_\lambda$ behind Bewley–Kohlberg [4]; see Attia–Oliu-Barton, Shapley–Snow kernels, Proposition 3.4.1

import Mathlib
import Definitions.hex_78.hex_10.Def_StochGameMemory_Game

namespace StochGameMemory

/-- Algebraicity of the discounted value (Shapley–Snow kernels): for every state `z` there is a
finite family of polynomials `Q(λ, w) ∈ ℝ[λ][w]` such that for every `λ ∈ (0, 1]` some member
`Q` of the family has `Q(λ, ·) ≢ 0` and `Q(λ, v_λ(z)) = 0`. -/
theorem discValue_algebraic
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (z : Z) :
    ∃ Q : Finset (Polynomial (Polynomial ℝ)), ∀ lam ∈ Set.Ioc (0 : ℝ) 1, ∃ q ∈ Q,
      q.map (Polynomial.evalRingHom lam) ≠ 0 ∧
        (q.map (Polynomial.evalRingHom lam)).eval (Γ.discValue lam z) = 0 := by sorry

end StochGameMemory
