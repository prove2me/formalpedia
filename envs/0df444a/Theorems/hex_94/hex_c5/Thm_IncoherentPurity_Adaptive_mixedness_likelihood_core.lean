-- Prove2me | Theorems.hex_94.hex_c5.Thm_IncoherentPurity_Adaptive_mixedness_likelihood_core
-- name    : IncoherentPurity.Adaptive.mixedness_likelihood_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:50:18.386392+00:00
-- url     : https://prove2.me/theorems/94c51f7f-2fa9-47dd-acb5-e38a8496a23c
-- title:
--   Likelihood core of the adaptive mixedness-testing lower bound
-- statement:
--   **Likelihood core of the adaptive mixedness-testing lower bound.**
--
--   There are absolute constants $c,\eta_0>0$ and $d_0>1$ with the following property. Let $d\ge d_0$, $0<\eta\le\eta_0$ and
--   $$N<c\,\frac{d^{3/2}}{\eta^2}.$$
--   Fix an orthonormal basis $(B_i)$ of the traceless Hermitian matrices (an encoding), and write $\Delta_\theta=\sum_i\theta_iB_i$. Let $\mu$ be a probability law on transcripts, and let $a_t(h)\in\mathbb R^{d^2-1}$ be vectors such that:
--
--   1. $a_t$ is measurable and depends only on the seed and the first $t+1$ outcomes;
--   2. $I+\Delta_{a_t(h)}\succeq0$ for every $h$;
--   3. for $t<N$, every coordinate of $a_t$ is a martingale difference under $\mu$: $\int g\,a_{t,i}\,d\mu=0$ for every bounded measurable $g$ that depends only on the first $t$ outcomes.
--
--   Then there are a variance $v>0$ and a measurable set $U$ of parameters such that:
--
--   - every $\theta\in U$ satisfies $\|\Delta_\theta\|_{\mathrm{op}}\le\frac1{2d}$ and $|\theta|^2>\eta^2/d$, so $\rho_\theta=I/d+\Delta_\theta$ is a valid state with $\|\rho_\theta-I/d\|_F^2>\eta^2/d$;
--   - $U$ has positive mass $\pi(U)>0$ under the Gaussian prior $\pi=N(0,vI)$;
--   - for every measurable set $A$ of transcripts,
--   $$\int_U\int_A\prod_{t<N}\bigl(1+\langle a_t(h),\theta\rangle\bigr)\,d\mu(h)\,d\pi(\theta)\le\pi(U)\Bigl(\mu(A)+\frac14\Bigr).$$
--
--   Equivalently, the truncated Gaussian mixture of tilted laws exceeds $\mu$ by at most $1/4$ on every event. This is the core of Chen–Huang–Li–Liu's Theorem 6.3 (case $A=I$), combined with Le Cam's two-point method (their Lemma 5.5). It is stated for abstract adapted, positive-type, centred tilt increments, which is exactly the structure produced by the likelihood-ratio representation of an adaptive incoherent protocol.
-- source:
--   Chen, Huang, Li, Liu, Tight bounds for quantum state certification with incoherent measurements, FOCS 2022, arXiv:2204.07155v2, Theorem 6.3 with A = I (pp.14-24) and Lemma 5.5 (Le Cam)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- Core of CLHL22 (arXiv:2204.07155v2) Theorem 6.3 with `A = I` (pp.14–24), stated for an
abstract adapted tilt: if `μ` is a probability law on transcripts and `a t` are adapted
(depend on the first `t+1` outcomes), PSD-type (`I + Σ aᵢBᵢ ⪰ 0`), conditionally centered
increments, then for `N ≪ d^{3/2}/η²` there is a Gaussian (GUE*-type) prior, truncated to a set
`U` of valid states with `‖ρ_θ - I/d‖²_HS = |θ|² > η²/d`, whose mixture of tilted laws is
`1/4`-close to `μ` on every event (Le Cam two-point bound, CLHL22 Lemma 5.5). -/
theorem mixedness_likelihood_core : ∃ (c η₀ : ℝ) (d₀ : ℕ), 0 < c ∧ 0 < η₀ ∧ 1 < d₀ ∧
  ∀ d : ℕ, d₀ ≤ d → ∀ η : ℝ, 0 < η → η ≤ η₀ →
  ∀ N : ℕ, (N : ℝ) < c * ((d : ℝ) * Real.sqrt d / η^2) →
  ∀ (E : Encoding d) (P : Protocol d) (μ : Measure (P.Seed × (ℕ → (Unit ⊕ P.Outcome)))),
    IsProbabilityMeasure μ →
  ∀ a : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec (gaussDim d),
    (∀ t, Measurable (a t)) →
    (∀ t h, a t h = a t (h.1, fun i => if i < t + 1 then h.2 i else Sum.inl ())) →
    (∀ t h, ((1 : Op d) + perturbation E (a t h)).PosSemidef) →
    (∀ t, t < N → ∀ g : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ, Measurable g →
      (∀ h, |g h| ≤ 1) → (∀ h, g h = g (h.1, fun i => if i < t then h.2 i else Sum.inl ())) →
      ∀ i, ∫ h, g h * a t h i ∂μ = 0) →
    ∃ (v : ℝ) (U : Set (Vec (gaussDim d))), 0 < v ∧ MeasurableSet U ∧
      (∀ θ ∈ U, opNorm (perturbation E θ) ≤ 1 / (2 * (d : ℝ)) ∧ η^2 / (d : ℝ) < normSq θ) ∧
      0 < gaussianPrior (gaussDim d) v U ∧
      ∀ A, MeasurableSet A →
        ∫⁻ θ in U, (∫⁻ h in A, ∏ t ∈ Finset.range N, ENNReal.ofReal (1 + dot (a t h) θ) ∂μ)
            ∂gaussianPrior (gaussDim d) v
          ≤ gaussianPrior (gaussDim d) v U * (μ A + ENNReal.ofReal (1/4 : ℝ)) := by sorry

end IncoherentPurity.Adaptive
