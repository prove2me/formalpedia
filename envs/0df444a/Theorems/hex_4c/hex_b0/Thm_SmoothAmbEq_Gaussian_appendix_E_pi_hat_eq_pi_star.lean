-- Prove2me | Theorems.hex_4c.hex_b0.Thm_SmoothAmbEq_Gaussian_appendix_E_pi_hat_eq_pi_star
-- name    : SmoothAmbEq.Gaussian.appendix_E_pi_hat_eq_pi_star
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:04:38.839467+00:00
-- url     : https://prove2.me/theorems/4cb0b464-649a-55be-99ce-1e37f3643600
-- title:
--   Proof of Lemma 5.3: the maximizer $\hat\pi$ of (E.3) equals $\pi^*$
-- statement:
--   Let $t\ge0$ and $\beta\in\mathbb R$, and let $f^z(t,\beta)=\frac12m_1\beta^2+m_2\beta z+\frac12m_3z^2+m_4\beta+m_5z+m_6$ be the quadratic (5.9), so that $f^z_\beta(t,\beta)=m_1\beta+m_2z+m_4$ (all $m_i=m_i(t)$). Let $Z\sim N(\beta,\zeta(t))$. Assume $\zeta(t)^{-1}-\alpha m_3(t)>0$ and the relations (5.11) of Lemma 5.3,
--   $$m_4(t)=-rm_1(t)-rm_2(t),\qquad m_5(t)=-rm_2(t)-rm_3(t).$$
--
--   **Claim.** With
--   $$\pi_A=\frac{\mathbf E[Ze^{\alpha f^Z(t,\beta)}]}{\mathbf E[e^{\alpha f^Z(t,\beta)}]}-\beta,\qquad \pi_B=\frac{\zeta(t)\,\mathbf E[e^{\alpha f^Z(t,\beta)}f^Z_\beta(t,\beta)]}{\mathbf E[e^{\alpha f^Z(t,\beta)}]},$$
--   the maximizer (E.3) satisfies
--   $$\hat\pi(t,x,\beta)=\frac{e^{-r(T-t)}}{k\sigma^2}\Big[(\beta-r)+\pi_A+\pi_B\Big]=\frac{e^{-r(T-t)}}{k\sigma^2}\Big[a_1\big(t,m_2(t),m_3(t)\big)+\zeta(t)m_1(t)\Big](\beta-r)=\pi^*(t,x,\beta),$$
--   where $a_1(t,m_2,m_3)=\frac{(1+\zeta(t)m_2)(\zeta(t)^{-1}+\alpha m_2)}{\zeta(t)^{-1}-\alpha m_3}$.
--
--   This is the final step of the proof of Lemma 5.3. The unique maximizer of the quadratic (in $\pi$) objective in (5.14) is the candidate strategy $\pi^*$ of (5.12), so the supremum in (5.14) equals the value at $\pi^*$, which is $0$.
--
--   **Formalization Note** Expectations under $N(\beta,\zeta(t))$ are Bochner integrals against `gaussianReal β (ζ t).toNNReal`. The relations (5.11) and the positivity of $\zeta^{-1}-\alpha m_3$ are hypotheses here; under the hypotheses of Theorem 5.5 they hold on $[0,T]$ by Lemma 5.3 and the definition of a solution of (5.10). The value $\pi^*(t,x,\beta)$ does not depend on $x$.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix E (Proof of Lemma 5.3): equation (E.3) [label equ:piAB], the formulas for π_A and π_B that follow, and 'Substituting it into (E.3) and comparing π̂ with (5.12) yields π̂ = π*'

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace SmoothAmbEq.Gaussian

/-- Appendix E (proof of Lemma 5.3), conclusion `π̂ = π*`: if `ζ(t)⁻¹ - α m₃(t) > 0` and the
relations (5.11) `m₄ = -r m₁ - r m₂`, `m₅ = -r m₂ - r m₃` hold at `t`, then the maximizer (E.3)
`π̂ = e^{-r(T-t)}/(kσ²) [(β - r) + π_A + π_B]`, with `Z ∼ N(β, ζ(t))`,
`π_A = E[Z e^{αf^Z}]/E[e^{αf^Z}] - β` and `π_B = ζ(t) E[e^{αf^Z} f^Z_β]/E[e^{αf^Z}]`,
equals the candidate `π*(t, x, β)` of (5.12). -/
theorem appendix_E_pi_hat_eq_pi_star (M : Model) (c : Coeffs) (t x β : ℝ) (ht : 0 ≤ t)
    (hpos : 0 < (M.ζ t)⁻¹ - M.α * c.m₃ t)
    (hm4 : c.m₄ t = -M.r * c.m₁ t - M.r * c.m₂ t)
    (hm5 : c.m₅ t = -M.r * c.m₂ t - M.r * c.m₃ t) :
    Real.exp (-M.r * (M.T - t)) / (M.k * M.σ ^ 2) *
      ((β - M.r)
        + ((∫ z, z * Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal))
            / (∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal)) - β)
        + M.ζ t * (∫ z, Real.exp (M.α * fz c z t β) * (c.m₁ t * β + c.m₂ t * z + c.m₄ t)
              ∂(gaussianReal β (M.ζ t).toNNReal))
            / (∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal)))
      = piStar M c t x β := by
  sorry

end SmoothAmbEq.Gaussian
