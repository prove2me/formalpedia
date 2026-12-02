-- Prove2me | Theorems.hex_c4.hex_92.Thm_GPhNGIDiffusion_OccupationCLT_lemma_A_1_moments
-- name    : GPhNGIDiffusion.OccupationCLT.lemma_A_1_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:12:37.979136+00:00
-- url     : https://prove2.me/theorems/c492b1de-acb4-5bf0-963a-9779125965d3
-- title:
--   Lemma A.1 (moments): $\mathcal A V^\ell\le -c_1V^\ell+\breve c_\ell$ and $\mathbb E V^\ell(X^x_t)\le e^{-c_1t}V^\ell(x)+\breve c_\ell/c_1$
-- statement:
--   Let $X^x_t$ be the limiting diffusion (1.1) started at $x\in\mathbb R^d$, with generator $\mathcal A$ given in (1.4). There is a Lyapunov function $V\in C^2(\mathbb R^d)$ (the Dieker–Gao function (A.2)) and constants $a,c_1>0$, $A,B,C$ such that
--   $$
--   a|y|^2\le V(y)\le A|y|^2+B,\qquad |\nabla V(y)|\le C(1+|y|)\qquad(y\in\mathbb R^d),
--   $$
--   and for every integer $\ell\ge1$ there is a constant $\breve c_\ell\ge0$ with the following properties.
--
--   1. **Lyapunov condition for $V^\ell$:** $\mathcal A V^\ell(y)\le -c_1V^\ell(y)+\breve c_\ell$ for all $y$.
--   2. **Moment bound:** for all $x$ and $t\ge0$, $V^\ell(X^x_t)$ is integrable and
--   $$
--   \mathbb E\,V^\ell(X^x_t)\le e^{-c_1t}V^\ell(x)+\frac{\breve c_\ell}{c_1}\bigl(1-e^{-c_1t}\bigr).
--   $$
--   3. **Invariant measure:** every invariant probability measure $\mu$ satisfies
--   $$
--   \mu(V^\ell)\le\frac{\breve c_\ell}{c_1},\qquad \mu(|\cdot|^{2\ell})\le\frac{\breve c_\ell}{c_1a^\ell}.
--   $$
--
--   This is the moment half of Lemma A.1. The exponential-ergodicity half (the weighted total-variation bound) is not part of this statement. These bounds supply the polynomial moment control used in the proofs of Proposition 3.1 ($\ell=2$) and Theorem 1.3 ($\ell=4$, through $\mathbb E|X^x_i|^8$ and $\mu(V^4)$).
--
--   **Formalization Note** $V$ is asserted to exist with the properties (A.3)–(A.5) of the Dieker–Gao function rather than defined explicitly. Lower integrals $\int^-$ are used for the invariant-measure bounds.
-- source:
--   Jin, Pang, Xu, Xu, An Approximation to the Invariant Measure of the Limiting Diffusion of G/Ph/n+GI Queues in the Halfin-Whitt Regime and Related Asymptotics, arXiv:2209.07361v1, Appendix A, Lemma A.1 (first display, estimate (A.6) E V^l(X_t^x) <= e^{-c_1 t}V^l(x) + c_l(1-e^{-c_1t})/c_1, and mu(V^l) <= c_l/c_1, mu(|.|^{2l}) <= C); proof part (i)

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Definitions.hex_a8.hex_6c.Def_GPhNGIDiffusion_OccupationCLT_Generator
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

theorem lemma_A_1_moments {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) :
    ∃ V : E d → ℝ, ContDiff ℝ 2 V ∧ ∃ a A Bc C c₁ : ℝ, 0 < a ∧ 0 < c₁ ∧
      (∀ y, a * ‖y‖ ^ 2 ≤ V y ∧ V y ≤ A * ‖y‖ ^ 2 + Bc) ∧
      (∀ y, ‖fderiv ℝ V y‖ ≤ C * (1 + ‖y‖)) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ cℓ : ℝ, 0 ≤ cℓ ∧
        (∀ y, M.gen (fun z => V z ^ ℓ) y ≤ -c₁ * V y ^ ℓ + cℓ) ∧
        (∀ (x : E d) (t : ℝ≥0), Integrable (fun ω => V (X x t ω) ^ ℓ) P ∧
          ∫ ω, V (X x t ω) ^ ℓ ∂P ≤
            Real.exp (-c₁ * t) * V x ^ ℓ + cℓ / c₁ * (1 - Real.exp (-c₁ * t))) ∧
        ∀ μ : Measure (E d), IsProbabilityMeasure μ → IsInvariant P X μ →
          ∫⁻ y, ENNReal.ofReal (V y ^ ℓ) ∂μ ≤ ENNReal.ofReal (cℓ / c₁) ∧
          ∫⁻ y, ‖y‖ₑ ^ (2 * ℓ) ∂μ ≤ ENNReal.ofReal (cℓ / (c₁ * a ^ ℓ)) := by sorry

end GPhNGIDiffusion.OccupationCLT
