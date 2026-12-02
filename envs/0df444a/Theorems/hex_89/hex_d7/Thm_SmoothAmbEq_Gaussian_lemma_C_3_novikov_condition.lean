-- Prove2me | Theorems.hex_89.hex_d7.Thm_SmoothAmbEq_Gaussian_lemma_C_3_novikov_condition
-- name    : SmoothAmbEq.Gaussian.lemma_C_3_novikov_condition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:25:39.804013+00:00
-- url     : https://prove2.me/theorems/89d703d3-860a-50b3-bc61-1383c91aefa0
-- title:
--   Novikov's condition for the exponential martingale of Lemma C.3
-- statement:
--   Let $W$ be a standard Brownian motion, $z\in\mathbb R$, and let $\beta^z$ be the posterior-mean process (C.1) started at $\beta^z_0=\beta_0$:
--   $$\beta^z_u=\zeta(u)\Big[\sigma_0^{-2}\beta_0+z\sigma^{-2}u+\sigma^{-1}W_u\Big],\qquad \zeta(u)=\frac{\sigma^2\sigma_0^2}{\sigma^2+u\sigma_0^2}.$$
--
--   **Claim.** For every $K\ge0$ there is $h>0$ such that for every $t\in[0,T)$ and all functions $f_1,f_2$ with $|f_1|,|f_2|\le K$,
--   $$\mathbf E\Big[\exp\Big(\frac12\int_t^{(t+h)\wedge T}\big[f_1(u)\beta^z_u+f_2(u)\big]^2\,du\Big)\Big]<\infty .$$
--
--   This is Novikov's condition in the proof of Lemma C.3. It makes the stochastic exponential of $\int[f_1\beta^z+f_2]\,dW$ a martingale on each short interval $[t,(t+h)\wedge T]$. Since $h$ does not depend on $t$, concatenating over a partition of $[0,T]$ with mesh smaller than $h$ gives the martingale property on all of $[0,T]$. Lemma C.3 is used in Step 1 of Appendix G for the martingale property of $g^z(t,X^{z,\pi^*}_t,\beta^z_t)$. Here $h$ depends only on $K$ and the model, not on $t$, $z$ or $f_1,f_2$.
--
--   **Formalization Note** The expectation is a lower Lebesgue integral; finiteness is stated as $<\infty$. If $u\mapsto[f_1(u)\beta^z_u+f_2(u)]^2$ is not integrable on a path, the Bochner time integral is $0$ and the bound is trivial on that path.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix C (Some Results on β^z), proof of Lemma C.3: 'E[exp(½∫_t^{(t+h)∧T}[f₁(u)β^z_u+f₂(u)]²du)] < ∞, i.e., Novikov's condition is satisfied'

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Novikov's condition in the proof of Lemma C.3 (Appendix C): for every bound `K ≥ 0` there is
`h > 0` such that for every `t ∈ [0, T)` and all functions `f₁, f₂` bounded by `K`,
`E[exp(½ ∫_t^{(t+h)∧T} [f₁(u)β^z_u + f₂(u)]² du)] < ∞`, where `β^z` is the posterior-mean process
(C.1) started at `β^z_0 = β₀`. -/
theorem lemma_C_3_novikov_condition (M : Model) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z K : ℝ) (hK : 0 ≤ K) :
    ∃ h > (0 : ℝ), ∀ t ∈ Ico 0 M.T, ∀ f₁ f₂ : ℝ → ℝ, (∀ u, |f₁ u| ≤ K) → (∀ u, |f₂ u| ≤ K) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (1 / 2 *
        ∫ u in t..min (t + h) M.T, (f₁ u * betaZ M W z 0 M.β₀ u ω + f₂ u) ^ 2)) ∂P < ⊤ := by
  sorry

end SmoothAmbEq.Gaussian
