-- Prove2me | Theorems.hex_da.hex_03.Thm_SmoothAmbEq_Gaussian_appendix_F_uniqueness
-- name    : SmoothAmbEq.Gaussian.appendix_F_uniqueness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:18:15.263159+00:00
-- url     : https://prove2.me/theorems/da03aef0-8ca4-5a2d-8ea4-969057274db9
-- title:
--   Uniqueness for (F.11): $\Psi(n(t))=\sigma^{-2}\zeta(T)t$
-- statement:
--   Let $\psi(x)=e^{\frac{x}{1-x}}(1-x)^{\frac{\alpha-2}{\alpha-1}}(1-\alpha x)^{\frac{\alpha}{\alpha-1}}$ and $\Psi(x)=\int_0^x\psi(s)^{-1}ds$, as in the proof of Proposition 5.4. Consider the initial value problem (F.11)
--   $$n'(t)=\sigma^{-2}\zeta(T)\,\psi(n(t)),\qquad n(0)=0,\qquad t\in[0,T].$$
--
--   **Claim.** Let $n_1,n_2$ be solutions of (F.11) on $[0,T]$ (derivatives within $[0,T]$) with $1-n_i(t)>0$ and $1-\alpha n_i(t)>0$ for all $t\in[0,T]$. Then
--
--   1. $\Psi(n_1(t))=\sigma^{-2}\zeta(T)\,t$ for all $t\in[0,T]$;
--   2. $n_1(t)=n_2(t)$ for all $t\in[0,T]$.
--
--   This is the uniqueness footnote in the proof of Proposition 5.4(c). The chain rule gives $\frac{d}{dt}\Psi(n(t))=n'(t)/\psi(n(t))=\sigma^{-2}\zeta(T)$, so $\Psi(n(t))=\sigma^{-2}\zeta(T)t$ since $\Psi(0)=0$. As $\Psi$ is strictly increasing, this forces $n(t)=\Psi^{-1}(\sigma^{-2}\zeta(T)t)$.
--
--   **Formalization Note** The domain condition $1-x>0$, $1-\alpha x>0$ is the open convex set on which $\psi$ is continuous and positive. It contains the interval $[0,\frac1{\alpha\vee1})$ used in the paper. Strict monotonicity of $\Psi$ on this set replaces the explicit inverse $\Psi^{-1}$.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix F (Proof of Proposition 5.4), case α > 1, footnote: 'The uniqueness is clear. Suppose that n(t) is another solution to (F.11). Then the chain rule implies dΨ(n(t))/dt = Ψ'(n(t))n'(t) = n'(t)/ψ(n(t)) = σ^{-2}ζ(T) ... n(t) = Ψ^{-1}(σ^{-2}ζ(T)t)'

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open Set

namespace SmoothAmbEq.Gaussian

/-- Appendix F (proof of Proposition 5.4), uniqueness footnote for (F.11): if `n` solves
`n' = σ⁻² ζ(T) ψ(n)`, `n(0) = 0` on `[0, T]` and stays where `1 - n > 0`, `1 - αn > 0`, then
`Ψ(n(t)) = σ⁻² ζ(T) t` for all `t ∈ [0, T]`; in particular two such solutions coincide. -/
theorem appendix_F_uniqueness (M : Model) (n₁ n₂ : ℝ → ℝ)
    (hn₁ : ∀ t ∈ Icc 0 M.T, HasDerivWithinAt n₁ (M.ζ M.T / M.σ ^ 2 * ψ M (n₁ t)) (Icc 0 M.T) t)
    (hn₂ : ∀ t ∈ Icc 0 M.T, HasDerivWithinAt n₂ (M.ζ M.T / M.σ ^ 2 * ψ M (n₂ t)) (Icc 0 M.T) t)
    (h₁0 : n₁ 0 = 0) (h₂0 : n₂ 0 = 0)
    (hU₁ : ∀ t ∈ Icc 0 M.T, 0 < 1 - n₁ t ∧ 0 < 1 - M.α * n₁ t)
    (hU₂ : ∀ t ∈ Icc 0 M.T, 0 < 1 - n₂ t ∧ 0 < 1 - M.α * n₂ t) :
    (∀ t ∈ Icc 0 M.T, Ψ M (n₁ t) = M.ζ M.T / M.σ ^ 2 * t) ∧ ∀ t ∈ Icc 0 M.T, n₁ t = n₂ t := by
  sorry

end SmoothAmbEq.Gaussian
