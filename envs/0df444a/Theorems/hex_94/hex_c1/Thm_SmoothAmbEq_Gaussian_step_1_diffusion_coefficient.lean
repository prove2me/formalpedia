-- Prove2me | Theorems.hex_94.hex_c1.Thm_SmoothAmbEq_Gaussian_step_1_diffusion_coefficient
-- name    : SmoothAmbEq.Gaussian.step_1_diffusion_coefficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:16:11.9029+00:00
-- url     : https://prove2.me/theorems/94c1ac2b-605a-5e97-8fd4-6d2d71510176
-- title:
--   Step 1 of Appendix G: the diffusion coefficient of g^z along the π* wealth (sign of rA corrected)
-- statement:
--   Let $g^z(t,x,\beta)=-\frac1k\exp\{-ke^{r(T-t)}x+f^z(t,\beta)\}$ be the candidate value function (5.8), with $f^z(t,\beta)=\frac12m_1\beta^2+m_2\beta z+\frac12m_3z^2+m_4\beta+m_5z+m_6$ as in (5.9). Let $\pi^*$ be the candidate strategy (5.12), written as in Step 1 of Appendix G:
--   $$\pi^*(t,x,\beta)=\frac{e^{-r(T-t)}}{k\sigma^2}A(t)(\beta-r),\qquad A(t)=a_1\big(t,m_2(t),m_3(t)\big)+\zeta(t)m_1(t).$$
--
--   **Claim.** For all $t,x,\beta,z$, the diffusion coefficient of $g^z(t,X^{z,\pi^*}_t,\beta^z_t)$ given by Itô's formula satisfies
--   $$g^z_x\,\pi^*\sigma+g^z_\beta\,\sigma^{-1}\zeta(t)=g^z\,\sigma^{-1}\Big[\big(-A(t)+\zeta(t)m_1(t)\big)\beta+\big(rA(t)+\zeta(t)m_2(t)z+\zeta(t)m_4(t)\big)\Big],$$
--   where all functions are evaluated at $(t,x,\beta)$.
--
--   This is the computation in Step 1 of Appendix G, which shows that $g^z(t,X^{z,\pi^*}_t,\beta^z_t)$ is a stochastic exponential with an integrand affine in $\beta^z_t$ with bounded coefficients; Lemma C.3 then gives the martingale property. The paper prints the constant term as $-rA(t)+\zeta(t)m_2(t)z+\zeta(t)m_4(t)$. The correct sign of $rA(t)$ is $+$, because $-ke^{r(T-t)}\pi^*\sigma=-\sigma^{-1}A(t)(\beta-r)$. Boundedness of the coefficients, and hence the conclusion of Step 1, is unaffected.
--
--   **Formalization Note** $g^z_x$ and $g^z_\beta$ are the ordinary derivatives `deriv` of $g^z$ in $x$ and in $\beta$.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix G (Proof of Theorem 5.5), Step 1: the rewriting (G.1) of π* and the Itô-formula display for dg^z(t, X^{z,π*}_t, β^z_t)

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Appendix G, Step 1 (Itô's formula for `g^z(t, X^{z,π*}_t, β^z_t)`): the diffusion coefficient
`g_x π* σ + g_β σ⁻¹ ζ` of `dg^z` equals
`g^z σ⁻¹ [(-A(t) + ζ(t)m₁(t)) β + (rA(t) + ζ(t)m₂(t)z + ζ(t)m₄(t))]` with
`A(t) = a₁(t, m₂(t), m₃(t)) + ζ(t)m₁(t)` (the paper prints `-rA(t)`; the sign is `+rA(t)`). -/
theorem step_1_diffusion_coefficient (M : Model) (c : Coeffs) (z t x β : ℝ) :
    deriv (fun y => gz M c z t y β) x * piStar M c t x β * M.σ
      + deriv (fun b => gz M c z t x b) β * (M.σ)⁻¹ * M.ζ t
    = gz M c z t x β * (M.σ)⁻¹ *
      ((-(a₁ M t (c.m₂ t) (c.m₃ t) + M.ζ t * c.m₁ t) + M.ζ t * c.m₁ t) * β
        + (M.r * (a₁ M t (c.m₂ t) (c.m₃ t) + M.ζ t * c.m₁ t) + M.ζ t * c.m₂ t * z
          + M.ζ t * c.m₄ t)) := by
  sorry

end SmoothAmbEq.Gaussian
