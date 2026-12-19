-- Prove2me | Theorems.hex_5f.hex_73.Thm_ChoresWMMS_universal_factor_bracket
-- name    : ChoresWMMS.universal_factor_bracket
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:55:46.999112+00:00
-- url     : https://prove2.me/theorems/5f7325cf-5629-5c54-8702-5832c9d41b75
-- title:
--   The optimal universal WMMS factor $\Gamma$ satisfies $e\le\Gamma\le\alpha^\star$
-- statement:
--   The optimal universal WMMS factor for chores lies between $e$ and $\alpha^\star$.
--
--   Let $\Gamma$ be the optimal universal existence factor: the infimum of all $\alpha$ such that **every** valid instance of weighted chore allocation (finitely many agents, at least one, with positive weights; finitely many chores; nonnegative additive costs) admits an $\alpha$-WMMS allocation. Let
--   $$
--   \alpha^\star=\inf_{1<\rho<r}\Bigl(\rho+\frac{1+\ln(r/\rho)}{(1+\ln\rho)/\rho-1/r}\Bigr)\approx 4.1242345 .
--   $$
--   Then
--   $$
--   e\;\le\;\Gamma\;\le\;\alpha^\star .
--   $$
--
--   This is the headline statement of the source. The upper bound comes from the universal $(\alpha^\star+\varepsilon)$-WMMS existence (Theorem 4.2). The lower bound comes from the explicit instances admitting no $(e-\varepsilon)$-WMMS allocation (Theorem 5.1). Nguyen et al. define $\Gamma=\sup_I\gamma(I)$ with $\gamma(I)$ the best factor achievable on $I$.
--
--   **Formalization Note** Instances are indexed by `Fin n` agents ($n\ge1$, via `NeZero n`) and `Fin m` chores. $\Gamma$ and $\alpha^\star$ are written as `sInf` of the corresponding sets of reals.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Abstract and Section 5, p. 11: Γ = sup_I γ(I) the optimal universal existence factor; Theorem 4.2 (upper bound α⋆ + ε, p. 4) and Theorem 5.1 (existential lower bound e − ε, p. 11).

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

theorem universal_factor_bracket :
    Real.exp 1 ≤ sInf {α : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I α A} ∧
    sInf {α : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I α A} ≤
      sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2}) := by sorry

end ChoresWMMS
