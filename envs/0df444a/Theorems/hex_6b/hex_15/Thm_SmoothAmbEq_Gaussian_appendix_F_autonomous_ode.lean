-- Prove2me | Theorems.hex_6b.hex_15.Thm_SmoothAmbEq_Gaussian_appendix_F_autonomous_ode
-- name    : SmoothAmbEq.Gaussian.appendix_F_autonomous_ode
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:15:03.492513+00:00
-- url     : https://prove2.me/theorems/6b152a6f-ad26-51ec-a5a2-09f118a1ca68
-- title:
--   (F.10)–(F.11): the autonomous ODE for $\hat m_2$ and $\bar m_2'=\sigma^{-2}\zeta(T)\psi(\bar m_2)$
-- statement:
--   Let $(m_2,m_3)$ solve the system (5.16) on $[0,T]$ with $\zeta(t)^{-1}-\alpha m_3(t)>0$. Put $\hat m_2(t)=\zeta(t)m_2(t)$, and assume $\alpha\ne1$ and $1+\hat m_2(t)>0$, $1+\alpha\hat m_2(t)>0$ on $[0,T]$. Let
--   $$\psi(x)=e^{\frac{x}{1-x}}(1-x)^{\frac{\alpha-2}{\alpha-1}}(1-\alpha x)^{\frac{\alpha}{\alpha-1}} .$$
--
--   **Claim.**
--
--   1. (F.10) For every $t\in[0,T]$ (derivative within $[0,T]$),
--   $$\hat m_2'(t)=\sigma^{-2}\zeta(T)\,e^{-\frac{\hat m_2(t)}{1+\hat m_2(t)}}\big[1+\hat m_2(t)\big]^{\frac{\alpha-2}{\alpha-1}}\big[1+\alpha\hat m_2(t)\big]^{\frac{\alpha}{\alpha-1}} .$$
--   2. (F.11) The time-reversed function $\bar m_2(t)=-\hat m_2(T-t)$ satisfies, for every $t\in[0,T]$,
--   $$\bar m_2'(t)=\sigma^{-2}\zeta(T)\,\psi\big(\bar m_2(t)\big),\qquad \bar m_2(0)=0 .$$
--
--   These are the two equations in the proof of Proposition 5.4 obtained by substituting (F.9) into (F.6). The second one is autonomous and separable. With $\Psi(x)=\int_0^x\psi(s)^{-1}ds$ it gives $\bar m_2(t)=\Psi^{-1}(\sigma^{-2}\zeta(T)t)$, and hence the closed form $\hat m_2(t)=-\Psi^{-1}(\sigma^{-2}\zeta(T)(T-t))$ of Proposition 5.4(c).
--
--   **Formalization Note** Derivatives are taken within $[0,T]$. The paper states (F.11) for $t\in[0,T)$; here it is stated on the closed interval. The positivity hypotheses on $1+\hat m_2$ and $1+\alpha\hat m_2$ are those of (F.9).
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix F (Proof of Proposition 5.4), case α ∉ {0,1}: equations (F.10) [label equ:hm2nn] and (F.11) [label equ:bm2], with ψ as defined there

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open Set

namespace SmoothAmbEq.Gaussian

/-- Appendix F (proof of Proposition 5.4), equations (F.10)–(F.11): under the hypotheses of (F.9),
`m̂₂ = ζ m₂` solves the autonomous equation
`m̂₂' = σ⁻² ζ(T) e^{-m̂₂/(1+m̂₂)} (1 + m̂₂)^{(α-2)/(α-1)} (1 + αm̂₂)^{α/(α-1)}`, and
`m̄₂(t) = -m̂₂(T - t)` solves `m̄₂' = σ⁻² ζ(T) ψ(m̄₂)`, `m̄₂(0) = 0`, on `[0, T]`. -/
theorem appendix_F_autonomous_ode (M : Model) (m₂ m₃ : ℝ → ℝ) (h : SolvesODE516 M m₂ m₃)
    (hα : M.α ≠ 1)
    (h1 : ∀ t ∈ Icc 0 M.T, 0 < 1 + M.ζ t * m₂ t)
    (h2 : ∀ t ∈ Icc 0 M.T, 0 < 1 + M.α * (M.ζ t * m₂ t)) :
    (∀ t ∈ Icc 0 M.T, HasDerivWithinAt (fun s => M.ζ s * m₂ s)
      (M.ζ M.T / M.σ ^ 2 * Real.exp (-(M.ζ t * m₂ t / (1 + M.ζ t * m₂ t)))
        * (1 + M.ζ t * m₂ t) ^ ((M.α - 2) / (M.α - 1))
        * (1 + M.α * (M.ζ t * m₂ t)) ^ (M.α / (M.α - 1))) (Icc 0 M.T) t) ∧
    (∀ t ∈ Icc 0 M.T, HasDerivWithinAt (fun s => -(M.ζ (M.T - s) * m₂ (M.T - s)))
      (M.ζ M.T / M.σ ^ 2 * ψ M (-(M.ζ (M.T - t) * m₂ (M.T - t)))) (Icc 0 M.T) t) ∧
    -(M.ζ (M.T - 0) * m₂ (M.T - 0)) = 0 := by
  sorry

end SmoothAmbEq.Gaussian
