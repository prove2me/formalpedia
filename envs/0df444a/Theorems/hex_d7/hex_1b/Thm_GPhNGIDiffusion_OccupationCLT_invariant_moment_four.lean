-- Prove2me | Theorems.hex_d7.hex_1b.Thm_GPhNGIDiffusion_OccupationCLT_invariant_moment_four
-- name    : GPhNGIDiffusion.OccupationCLT.invariant_moment_four
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:31:18.61495+00:00
-- url     : https://prove2.me/theorems/d71b7054-34b8-5197-b4e8-0ff6496be281
-- title:
--   Invariant measure has a finite fourth moment
-- statement:
--   Let $X^x$ be the limiting diffusion (1.1) of the $G/Ph/n+GI$ queue started at $x$, and let $\mu$ be an invariant probability measure of its Markov semigroup, i.e. $\int\mathbb P(X^x_t\in A)\,\mu(dx)=\mu(A)$ for all $t\ge0$ and Borel sets $A$. Then $\mu$ has a finite fourth moment:
--   $$\int_{\mathbb R^d}|y|^4\,\mu(dy)<\infty .$$
--
--   This is the case $\ell=2$ of the bound $\mu(|\cdot|^{2\ell})\le C$ in Lemma A.1. It follows from the Lyapunov estimate $\mathbb E V^\ell(X^x_t)\le e^{-c_1t}V^\ell(x)+\breve c_\ell/c_1$ together with $\hat c_1|y|^2\le V(y)$, by integrating against the invariant measure and letting $t\to\infty$. It ensures that the asymptotic variance $\mu(|\sigma'\nabla f|^2)$ in Theorem 1.3 is finite, since $|\nabla f(y)|\le C\|h\|_\infty(1+|y|^2)$ by Proposition 3.1.
--
--   **Formalization Note** The moment is a lower Lebesgue integral of $\|y\|_e^4$ in $[0,\infty]$.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1, Appendix A, Lemma A.1 (Lyapunov function V of Dieker-Gao): estimate E V^l(X_t^x) <= e^{-c_1 t} V^l(x) + c_l(1-e^{-c_1 t})/c_1, bounds c|y|^2 <= V(y) <= C|y|^2 + C', and mu(|.|^{2l}) <= C

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

/-- Lemma A.1 (bound `μ(|·|^{2ℓ}) ≤ C`, here `ℓ = 2`): every invariant probability measure `μ`
of the limiting diffusion has a finite fourth moment, `∫ |y|⁴ μ(dy) < ∞`. -/
theorem invariant_moment_four {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (μ : Measure (E d)) [IsProbabilityMeasure μ]
    (hμ : IsInvariant P X μ) :
    ∫⁻ y, ‖y‖ₑ ^ 4 ∂μ < ∞ := by sorry

end GPhNGIDiffusion.OccupationCLT
