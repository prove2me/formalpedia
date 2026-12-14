-- Prove2me | Theorems.hex_d7.hex_c2.Thm_SymQStab_Nine_lowBandSectionPointwise
-- name    : SymQStab.Nine.lowBandSectionPointwise
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T12:15:40.670356+00:00
-- url     : https://prove2.me/theorems/d7c2249a-1809-5c68-a85b-0199b4a5713a
-- title:
--   Pointwise section certificate for $F_9$ on $\rho\in[15/16,99/100]$
-- statement:
--   ## Pointwise section certificate on $\rho\in[15/16,99/100]$
--
--   Let $F_9(t)=36t^2+126t^4+84t^6+9t^8$, let $\tfrac{15}{16}\le\rho\le\tfrac{99}{100}$ and put $s=(400\rho-375)/21\in[0,1]$. For $p,q\ge0$ with $p+q\le1$ set
--
--   $$H(p,q)=\tfrac12\Bigl[F_9\bigl(\rho(1-p-q)+(p-q)\bigr)+F_9\bigl(-\rho(1-p-q)+(p-q)\bigr)\Bigr]-F_9(\rho).$$
--
--   Let $C,L,\alpha,\gamma,U,X$ be the explicit quadratic polynomials in $s$ (dyadic coefficients with denominator $1024$) written in the formal statement. Then
--
--   $$H\le L(p+q)+U(p^2+q^2)+Xpq,$$
--
--   $$H\le C+(L+\alpha)p+(L+\gamma)q+U(p^2+q^2)+Xpq,$$
--
--   $$H\le C+(L+\gamma)p+(L+\alpha)q+U(p^2+q^2)+Xpq.$$
--
--   **Role.** For a balanced monotone Boolean $g$ and a coordinate $i_0$, write $g=x_{i_0}(1-A_+-A_-)+A_+-A_-$ with $A_\pm\in\{0,1\}$ and $A_+A_-=0$, and let $p=T_\rho A_+$, $q=T_\rho A_-$. Pairing $x$ with $x\oplus e_{i_0}$ gives $\mathbb{E}[F_9(T_\rho g)]-F_9(\rho)=\mathbb{E}[H(p,q)]$. The three inequalities are the pointwise majorants on the events $A_+=A_-=0$, $A_+=1$ and $A_-=1$. Together with a level-by-level Parseval bound they prove $\mathbb{E}[F_9(T_\rho g)]<F_9(\rho)$ whenever $\hat g(i_0)\ge 7/20$ and $\rho\in(15/16,99/100]$, which is the section case of `SymQStab.Nine.exteriorHighMidCoeffLowBand`.
-- source:
--   arXiv:2612.11578 (Symmetric q-stability of Boolean functions on [1/2,9]), Proposition 4.29 (Claim 5), Claim 5a (section relaxations along the top coordinate on [15/16, 99/100]).

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec

open SymQStab.Spec (F9)

theorem SymQStab.Nine.lowBandSectionPointwise :
    ∀ (ρ p q : ℝ), 15 / 16 ≤ ρ → ρ ≤ 99 / 100 → 0 ≤ p → 0 ≤ q → p + q ≤ 1 →
      let s : ℝ := (400 * ρ - 375) / 21
      let H : ℝ := (F9 (ρ * (1 - p - q) + (p - q)) + F9 (-(ρ * (1 - p - q)) + (p - q))) / 2 - F9 ρ
      let C : ℝ := (627411 / 1024 + 83241 / 512 * s + 100067 / 1024 * s ^ 2)
      let L : ℝ := ((-20367 / 32) + (-150851 / 1024) * s + (-24321 / 256) * s ^ 2)
      let α : ℝ := ((-1348547 / 1024) + (-252975 / 1024) * s + (-99561 / 512) * s ^ 2)
      let γ : ℝ := (127163 / 512 + (-25053 / 1024) * s + (-205665 / 1024) * s ^ 2)
      let U : ℝ := (1438341 / 1024 + 189361 / 1024 * s + 190851 / 1024 * s ^ 2)
      let X : ℝ := ((-542563 / 1024) + 21035 / 256 * s + 411085 / 1024 * s ^ 2)
      H ≤ L * (p + q) + U * (p ^ 2 + q ^ 2) + X * (p * q) ∧
      H ≤ C + (L + α) * p + (L + γ) * q + U * (p ^ 2 + q ^ 2) + X * (p * q) ∧
      H ≤ C + (L + γ) * p + (L + α) * q + U * (p ^ 2 + q ^ 2) + X * (p * q) := by sorry
