-- Prove2me | Theorems.hex_7c.hex_f3.Thm_ChoresWMMS_exists_alpha_star_wmms
-- name    : ChoresWMMS.exists_alpha_star_wmms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:59:12.937969+00:00
-- url     : https://prove2.me/theorems/7cf349d0-31fe-56cd-9123-701ecf3d2f33
-- title:
--   Every instance admits an $\alpha^\star$-WMMS allocation ($\alpha^\star\approx4.1242$)
-- statement:
--   Every instance admits an $\alpha^\star$-WMMS allocation, with no $\varepsilon$ loss.
--
--   Let
--   $$
--   \alpha^\star=\min_{1<\rho<r}\Bigl(\rho+\frac{1+\ln(r/\rho)}{(1+\ln\rho)/\rho-1/r}\Bigr)\approx4.1242345 .
--   $$
--   Every valid instance of weighted chore allocation (finite nonempty set of agents with positive weights, finite set of chores, nonnegative additive costs) admits an allocation $A$ with
--   $$
--   v_i(A_i)\le\alpha^\star\,\mathrm{WMMS}_i\qquad\text{for every agent } i .
--   $$
--
--   The source states the universal upper bound as an $\alpha(\rho,r)$-WMMS allocation for every $r>\rho>1$ (Theorem 4.2), with $\alpha^\star$ defined as a minimum. Because the minimum is attained (Lemma 4.1), the existential bound holds at $\alpha^\star$ itself, not only at $\alpha^\star+\varepsilon$.
--
--   **Formalization Note** $\alpha^\star$ is written as the `sInf` of the image of $\{(\rho,r):1<\rho<r\}$; attainment is part of the proof.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Theorem 4.2 (p. 4: 'admits an α(ρ, r)-WMMS allocation for every r > ρ > 1') with α⋆ = min_{(ρ,r)∈Ω} α(ρ, r) (p. 4) and Lemma 4.1.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

theorem exists_alpha_star_wmms {N M : Type} [Fintype N] [DecidableEq N]
    [Nonempty N] [Fintype M] [DecidableEq M] (I : ChoresWMMS.Instance N M) (hI : I.Valid) :
    ∃ A : M → N, IsApproxWMMS I
      (sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2})) A := by sorry

end ChoresWMMS
