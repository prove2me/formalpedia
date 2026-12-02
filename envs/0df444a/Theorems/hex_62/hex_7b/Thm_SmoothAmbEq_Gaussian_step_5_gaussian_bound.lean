-- Prove2me | Theorems.hex_62.hex_7b.Thm_SmoothAmbEq_Gaussian_step_5_gaussian_bound
-- name    : SmoothAmbEq.Gaussian.step_5_gaussian_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:35:51.85516+00:00
-- url     : https://prove2.me/theorems/627b5eb1-8595-5ab0-8162-51cf9a7f0cd5
-- title:
--   Posterior Gaussian bound of Step 5 (convex case)
-- statement:
--   Let $\zeta(t)=\sigma^2\sigma_0^2/(\sigma^2+t\sigma_0^2)$ be the posterior variance and assume, as in Theorem 5.5, that
--
--   $$\alpha>1-\frac{\sigma^2}{2\sigma_0^2T}.$$
--
--   Then:
--
--   1. $2(1-\alpha)\sigma^{-2}(T-t)\zeta(t)<1$ for every $t\in[0,T]$;
--   2. for every $t\in[0,T]$, $\beta\in\mathbb R$ and every $\varepsilon$ with $2\varepsilon\zeta(t)+2(1-\alpha)\sigma^{-2}(T-t)\zeta(t)<1$, the posterior expectation
--   $$\mathbf E\Big[\exp\big(\varepsilon Z^2+(\alpha-1)\sigma^{-2}(t-T)(Z-r)^2\big)\,\Big|\,\beta_t=\beta\Big],\qquad Z\sim N(\beta,\zeta(t)),$$
--   is finite.
--
--   These are the Gaussian estimates of Step 5 of the proof of Theorem 5.5, the convex case $\alpha<1$. There $\phi'(g^{Z,\pi_{t,h}})$ is controlled through the Merton value function $\bar g^z(t,x)=-\frac1k\exp[-b(t)x+\frac12\sigma^{-2}(t-T)(z-r)^2]$, and the resulting weight must be integrable under the posterior. Item 1 is where the lower bound on $\alpha$ in Theorem 5.5 enters.
--
--   **Formalization Note** The posterior expectation is the lower Lebesgue integral of `ENNReal.ofReal` of the integrand against `posterior M t β` $=N(\beta,\zeta(t))$. Item 2 is stated for every real $\alpha$ satisfying the hypothesis, not only $\alpha<1$.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, p. 42, Appendix G (proof of Theorem 5.5), Step 5: '2(1-alpha) sigma^{-2}(T-t) zeta(t) < 1' and the final display with Lemma C.2

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_60.hex_fe.Def_SmoothAmbEq_Gaussian_Equilibrium

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Appendix G, Step 5, p. 42. If `α > 1 - σ²/(2σ₀²T)` then `2(1-α)σ⁻²(T-t)ζ(t) < 1` for
`t ∈ [0, T]`, and for every `ε` with `2εζ(t) + 2(1-α)σ⁻²(T-t)ζ(t) < 1` the posterior expectation
`E[exp(εZ² + (α-1)σ⁻²(t-T)(Z-r)²) | β_t = β]`, `Z ∼ N(β, ζ(t))`, is finite. -/
theorem step_5_gaussian_bound (M : Model) (hα : 1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T)) < M.α) :
    (∀ t ∈ Icc 0 M.T, 2 * (1 - M.α) * (M.σ ^ 2)⁻¹ * (M.T - t) * M.ζ t < 1) ∧
    ∀ t ∈ Icc 0 M.T, ∀ β ε : ℝ,
      2 * ε * M.ζ t + 2 * (1 - M.α) * (M.σ ^ 2)⁻¹ * (M.T - t) * M.ζ t < 1 →
      ∫⁻ z, ENNReal.ofReal (Real.exp (ε * z ^ 2 + (M.α - 1) * (M.σ ^ 2)⁻¹ * (t - M.T) *
        (z - M.r) ^ 2)) ∂(posterior M t β) < ⊤ := by sorry

end SmoothAmbEq.Gaussian
