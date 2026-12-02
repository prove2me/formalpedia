-- Prove2me | Theorems.hex_90.hex_f3.Thm_GPhNGIDiffusion_OccupationCLT_semigroup_gradient_bound
-- name    : GPhNGIDiffusion.OccupationCLT.semigroup_gradient_bound
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T15:24:26.842385+00:00
-- url     : https://prove2.me/theorems/90f3cf57-dcb1-5a0b-a06c-4ce2c7cb2609
-- title:
--   Gradient estimate $|\nabla P_t h(x)|\le C\|h\|(1+|x|^2)\,t^{-1/2}e^{-ct}$ for the diffusion semigroup
-- statement:
--   Let $(P_t)_{t\ge0}$ be the semigroup of the limiting diffusion (1.1),
--
--   $$
--   P_t h(x)=\mathbb E\,h(X^x_t),\qquad dX^x_t=g(X^x_t)\,dt+\sigma\,dB_t,\quad X^x_0=x,
--   $$
--
--   and let $\mu$ be an invariant probability measure. There are constants $C,c>0$ with the following property. For every bounded measurable $h:\mathbb R^d\to\mathbb R$ with $|h|\le K$ and every $t>0$, the function $P_th$ is differentiable on $\mathbb R^d$, and for all $x\in\mathbb R^d$
--
--   $$
--   \|\nabla P_t h(x)\|\ \le\ C\,K\,(1+|x|^2)\,t^{-1/2}\,e^{-ct}.
--   $$
--
--   This is the gradient estimate behind part (ii) of the proof of Proposition 3.1 in the Appendix. For small $t$ it is the Bismut–Elworthy–Li bound $|\nabla_u\mathbb E[h(X^x_t)]|=|\mathbb E[h(X^x_t)\,\mathcal I^x_u(t)]|\le \|h\|_\infty\,\mathbb E|\mathcal I^x_u(t)|\le C\|h\|_\infty|u|\,t^{-1/2}$ (the Bismut formula of Lemma 3.3 together with the moment bound of Lemma 3.6, as in the estimates labelled e:Nfx0–e:Nfx2 in the source). For large $t$, the same formula applied to $P_{t-1}h-\mu(h)$, combined with the exponential ergodicity of Lemma A.1 and the moment bounds, gives the factor $(1+|x|^2)e^{-ct}$. Integrating the estimate over $t\in(0,\infty)$ yields the gradient bound $|\nabla f(x)|\le C\|h\|_\infty(1+|x|^2)$ for the Stein solution $f=-\int_0^\infty(P_th-\mu(h))\,dt$.
--
--   **Formalization Note** The bound is stated for the Fréchet derivative `fderiv ℝ (semigroup P X t h) x`, whose operator norm equals the Euclidean norm of the gradient.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1. Proof of Proposition 3.1 (ii) in the Appendix (estimates labelled e:Nfx0, e:Nfx1, e:Nfx2 and e:nuf in the LaTeX source); Bismut formula Lemma 3.3 (Section 3.2); moment bound of the weight I_u^x(t), Lemma 3.6; exponential ergodicity, Lemma A.1.

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

theorem semigroup_gradient_bound {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (μ : Measure (E d)) [IsProbabilityMeasure μ]
    (hμ : IsInvariant P X μ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ h : E d → ℝ, Measurable h → ∀ K : ℝ, (∀ y, |h y| ≤ K) →
      ∀ t : ℝ≥0, 0 < t → Differentiable ℝ (semigroup P X t h) ∧
        ∀ x : E d, ‖fderiv ℝ (semigroup P X t h) x‖ ≤
          C * K * (1 + ‖x‖ ^ 2) * (t : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * t)) := by sorry

end GPhNGIDiffusion.OccupationCLT
