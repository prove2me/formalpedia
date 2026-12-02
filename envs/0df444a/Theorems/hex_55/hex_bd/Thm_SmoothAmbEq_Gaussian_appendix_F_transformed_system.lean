-- Prove2me | Theorems.hex_55.hex_bd.Thm_SmoothAmbEq_Gaussian_appendix_F_transformed_system
-- name    : SmoothAmbEq.Gaussian.appendix_F_transformed_system
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:07:31.168476+00:00
-- url     : https://prove2.me/theorems/55bd1476-4ac8-51dd-9c5b-4f62eca1da18
-- title:
--   Appendix F: the transformed system (F.1)–(F.2), (F.6)–(F.7) for $\hat m_2=\zeta m_2$, $\hat m_3=\zeta^{-1}-\alpha m_3$
-- statement:
--   Let $(m_2,m_3)$ solve the system (5.16) on $[0,T]$, i.e.
--   $$\sigma^2m_2'=(1+\zeta m_2)a_1(t,m_2,m_3)+\zeta m_2,\qquad \sigma^2m_3'=-2\zeta m_2-\zeta^2m_2^2,\qquad m_2(T)=m_3(T)=0,$$
--   with $\zeta(t)^{-1}-\alpha m_3(t)>0$ and $a_1(t,m_2,m_3)=\frac{(1+\zeta m_2)(\zeta^{-1}+\alpha m_2)}{\zeta^{-1}-\alpha m_3}$. Put
--   $$\hat m_2(t)=\zeta(t)m_2(t),\qquad \hat m_3(t)=\zeta(t)^{-1}-\alpha m_3(t).$$
--
--   **Claim.** For every $t\in[0,T]$ (derivatives within $[0,T]$),
--
--   1. $\sigma^2\hat m_2'(t)=\zeta(t)[\hat m_2(t)+1]\,a_1(t,m_2(t),m_3(t))$  (F.1);
--   2. $\sigma^2m_3'(t)=-2\hat m_2(t)-\hat m_2(t)^2$  (F.2);
--   3. $\hat m_2'(t)=\sigma^{-2}\dfrac{[1+\hat m_2(t)]^2[1+\alpha\hat m_2(t)]}{\hat m_3(t)}$  (F.6);
--   4. $\hat m_3'(t)=\sigma^{-2}\big[1+2\alpha\hat m_2(t)+\alpha\hat m_2(t)^2\big]$  (F.7);
--
--   and the terminal values are $\hat m_2(T)=0$ and $\hat m_3(T)=\zeta(T)^{-1}$.
--
--   This change of variables is the starting point of the proof of Proposition 5.4. Combining (F.6) and (F.7) gives the separable relation (F.8) between $\hat m_2$ and $\hat m_3$, from which the closed-form solutions of Proposition 5.4 are obtained. The proof uses $\zeta'(t)=-\sigma^{-2}\zeta(t)^2$, equivalently $(\zeta^{-1})'=\sigma^{-2}$.
--
--   **Formalization Note** The paper writes the terminal condition of (F.7) as $\hat m_3(T)=\zeta(T)$. Since $m_3(T)=0$, the correct value is $\zeta(T)^{-1}$, which is also the value used later in the $\alpha=1$ case.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix F (Proof of Proposition 5.4): equations (F.1)-(F.2) [labels equ:ode:hm2, equ:ode:hm3] and (F.6)-(F.7) [labels equ:hm2n, equ:hm4n]; the terminal value of (F.7) printed as ζ(T) is corrected to ζ(T)^{-1}

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open Set

namespace SmoothAmbEq.Gaussian

/-- Appendix F (proof of Proposition 5.4), equations (F.1)–(F.2) and (F.6)–(F.7): if `(m₂, m₃)`
solves (5.16), then `m̂₂ = ζ m₂` and `m̂₃ = ζ⁻¹ - α m₃` satisfy on `[0, T]`
`σ² m̂₂' = ζ(m̂₂ + 1) a₁`, `σ² m₃' = -2m̂₂ - m̂₂²`, `m̂₂' = σ⁻²(1 + m̂₂)²(1 + αm̂₂)/m̂₃`,
`m̂₃' = σ⁻²(1 + 2αm̂₂ + αm̂₂²)`, with `m̂₂(T) = 0` and `m̂₃(T) = ζ(T)⁻¹`. -/
theorem appendix_F_transformed_system (M : Model) (m₂ m₃ : ℝ → ℝ)
    (h : SolvesODE516 M m₂ m₃) :
    (∀ t ∈ Icc 0 M.T,
      HasDerivWithinAt (fun s => M.ζ s * m₂ s)
        (M.ζ t * (M.ζ t * m₂ t + 1) * a₁ M t (m₂ t) (m₃ t) / M.σ ^ 2) (Icc 0 M.T) t ∧
      HasDerivWithinAt m₃ ((-2 * (M.ζ t * m₂ t) - (M.ζ t * m₂ t) ^ 2) / M.σ ^ 2) (Icc 0 M.T) t ∧
      HasDerivWithinAt (fun s => M.ζ s * m₂ s)
        ((1 + M.ζ t * m₂ t) ^ 2 * (1 + M.α * (M.ζ t * m₂ t))
          / ((M.ζ t)⁻¹ - M.α * m₃ t) / M.σ ^ 2) (Icc 0 M.T) t ∧
      HasDerivWithinAt (fun s => (M.ζ s)⁻¹ - M.α * m₃ s)
        ((1 + 2 * M.α * (M.ζ t * m₂ t) + M.α * (M.ζ t * m₂ t) ^ 2) / M.σ ^ 2) (Icc 0 M.T) t) ∧
    M.ζ M.T * m₂ M.T = 0 ∧ (M.ζ M.T)⁻¹ - M.α * m₃ M.T = (M.ζ M.T)⁻¹ := by
  sorry

end SmoothAmbEq.Gaussian
