-- Prove2me | Theorems.hex_be.hex_4f.Thm_StochGameMemory_discValue_holder_at_zero
-- name    : StochGameMemory.discValue_holder_at_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:21:53.396586+00:00
-- url     : https://prove2.me/theorems/be4fb215-83e2-5b0e-bfc4-c1d77f3fae7f
-- title:
--   Bewley–Kohlberg with a rate: $|v_\lambda-v|\le C\lambda^\beta$
-- statement:
--   Let $\Gamma$ be a finite stochastic game with nonempty state and action sets, $v_\lambda$ its $\lambda$-discounted value and $v=\lim_{\lambda\to0^+}v_\lambda$ (`limValue`). There are constants $\beta,C,\lambda_1>0$ such that
--   $$|v_\lambda(z)-v(z)|\le C\lambda^{\beta}\qquad\text{for all }0<\lambda<\lambda_1\text{ and all states }z .$$
--   In particular the limit $v$ exists.
--
--   The paper uses the Puiseux expansion of Bewley and Kohlberg to bound $\|dv_\lambda/d\lambda\|$; this power rate of convergence is all that the payoff analysis of Section 4 needs to control the change of $v_{\lambda(s)}$ between adjacent memory levels.
-- source:
--   Hansen, Ibsen-Jensen, Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Section 4, p. 13 (PDF 14), consequence of Bewley–Kohlberg [4]

import Mathlib
import Definitions.hex_78.hex_10.Def_StochGameMemory_Game

namespace StochGameMemory

/-- Bewley–Kohlberg, quantitative form: in every finite stochastic game the discounted values
converge to `v = limValue` as `λ → 0+` at a power rate: there are `β, C, λ₁ > 0` with
`|v_λ(z) − v(z)| ≤ C λ^β` for all `0 < λ < λ₁` and all states `z`. -/
theorem discValue_holder_at_zero
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) :
    ∃ β C lam₁ : ℝ, 0 < β ∧ 0 < C ∧ 0 < lam₁ ∧
      ∀ lam : ℝ, 0 < lam → lam < lam₁ → ∀ z, |Γ.discValue lam z - Γ.limValue z| ≤ C * lam ^ β := by sorry

end StochGameMemory
