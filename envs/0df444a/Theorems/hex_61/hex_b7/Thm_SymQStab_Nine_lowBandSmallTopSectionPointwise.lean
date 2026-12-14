-- Prove2me | Theorems.hex_61.hex_b7.Thm_SymQStab_Nine_lowBandSmallTopSectionPointwise
-- name    : SymQStab.Nine.lowBandSmallTopSectionPointwise
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T13:14:12.370668+00:00
-- url     : https://prove2.me/theorems/61b770d6-e6d2-51e9-9b63-a4356cbbbc1f
-- title:
--   Pointwise section certificate for $F_9$ on $\rho\in[15/16,99/100]$, threshold $\tau(\rho)$
-- statement:
--   ## Pointwise section certificate on $\rho\in[15/16,99/100]$ for the threshold $\tau(\rho)=\tfrac{33}{100}-\tfrac{11}{10}(\rho-\tfrac{15}{16})$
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
--   **Role.** This is the analogue of the proved `SymQStab.Nine.lowBandSectionPointwise` with new multipliers. For a balanced monotone Boolean $g$ and a coordinate $i_0$, write $g=x_{i_0}(1-A_+-A_-)+A_+-A_-$ and let $p=T_\rho A_+$, $q=T_\rho A_-$. Pairing $x$ with $x\oplus e_{i_0}$ gives $\mathbb{E}[F_9(T_\rho g)]-F_9(\rho)=\mathbb{E}[H(p,q)]$. The three inequalities are the majorants on the events $A_+=A_-=0$, $A_+=1$ and $A_-=1$. Together with a level-by-level Parseval bound they prove $\mathbb{E}[F_9(T_\rho g)]<F_9(\rho)$ whenever $\hat g(i_0)\ge\tau(\rho)$. This is the section case of the sketch of `SymQStab.Nine.exteriorHighMidCoeffLowBandSmallTop`.
-- source:
--   arXiv:2612.11578 (Symmetric q-stability of Boolean functions on [1/2,9]), Proposition 4.29 (Claim 5), Claim 5a (section relaxations along the top coordinate on [15/16, 99/100]).

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec

open SymQStab.Spec (F9)

theorem SymQStab.Nine.lowBandSmallTopSectionPointwise :
    ∀ (ρ p q : ℝ), 15 / 16 ≤ ρ → ρ ≤ 99 / 100 → 0 ≤ p → 0 ≤ q → p + q ≤ 1 →
      let s : ℝ := (400 * ρ - 375) / 21
      let H : ℝ := (F9 (ρ * (1 - p - q) + (p - q)) + F9 (-(ρ * (1 - p - q)) + (p - q))) / 2 - F9 ρ
      let C : ℝ := (314135 / 512 + 27323 / 128 * s + 19795 / 512 * s ^ 2)
      let L : ℝ := ((-326453 / 512) + (-52923 / 256) * s + (-14119 / 512) * s ^ 2)
      let α : ℝ := ((-1350033 / 1024) + (-188127 / 512) * s + (-64637 / 1024) * s ^ 2)
      let γ : ℝ := (126437 / 512 + (-152299 / 1024) * s + (-49587 / 1024) * s ^ 2)
      let U : ℝ := (719927 / 512 + 80413 / 256 * s + 47405 / 1024 * s ^ 2)
      let X : ℝ := ((-539579 / 1024) + 89169 / 256 * s + 39949 / 512 * s ^ 2)
      H ≤ L * (p + q) + U * (p ^ 2 + q ^ 2) + X * (p * q) ∧
      H ≤ C + (L + α) * p + (L + γ) * q + U * (p ^ 2 + q ^ 2) + X * (p * q) ∧
      H ≤ C + (L + γ) * p + (L + α) * q + U * (p ^ 2 + q ^ 2) + X * (p * q) := by sorry
