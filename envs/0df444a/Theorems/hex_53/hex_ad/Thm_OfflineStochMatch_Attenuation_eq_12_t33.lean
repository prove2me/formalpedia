-- Prove2me | Theorems.hex_53.hex_ad.Thm_OfflineStochMatch_Attenuation_eq_12_t33
-- name    : OfflineStochMatch.Attenuation.eq_12_t33
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:45:40.109181+00:00
-- url     : https://prove2.me/theorems/53ade1e8-ac2a-5216-9739-e517b3c62c9a
-- title:
--   Eq. (12) at $t_u=t_v=3$: $\tilde a(y_e)\int_0^1 \big((1+2x+2x^2)e^{-x(3-y_e)}\big)^2dx\ge\beta^*$
-- statement:
--   Let $\tilde a$ be the exponential attenuation function $\tilde a(z)=e^{-z/2}$ or the linear one $\tilde a(z)=1-z/2$ (Definition 4 with $\alpha=1/2$), and let $\beta^*=\int_0^1(e^{-2x}+xe^{-2x})^2dx\approx0.3828$. Then for every $y_e\in[0,1]$,
--
--   $$\tilde a(y_e)\int_0^1\left(e^{-x(3-y_e)}\,(1+2x+2x^2)\right)^2dx\;\ge\;\beta^* .$$
--
--   This is the lower bound (12) of the source when both endpoints of $e$ have patience $3$, evaluated with $y(E_1(u))=y(E_1(v))=1-y_e$. Each factor $e^{-x(3-y_e)}(1+2x+2x^2)=e^{-x(1-y_e)}\Pr[\mathrm{Pois}(2x)<3]$ is the Poisson lower envelope of the one-sided safety probability at an endpoint of patience $3$. The inequality says that two endpoints of patience $3$ already guarantee the target ratio $\beta^*$.
--
--   **Formalization Note** The minimum of the left-hand side over $y_e\in[0,1]$ exceeds $\beta^*$ by about $0.0024$.
-- source:
--   Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, §3.2.1 p. 13, eq. (12) with t_u = t_v = 3 and y(E_1(u)) = y(E_1(v)) = 1 - y_e (x_c = 1), where the source reports the minimum ≥ 0.385 > β*

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting

namespace OfflineStochMatch.Attenuation

theorem eq_12_t33 (aT : ℝ → ℝ) (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2))
    (ye : ℝ) (hye : ye ∈ Set.Icc (0 : ℝ) 1) :
    betaStar ≤ aT ye * ∫ x in (0 : ℝ)..1,
      (Real.exp (-(x * (3 - ye))) * (1 + 2 * x + 2 * x ^ 2)) ^ 2 := by sorry

end OfflineStochMatch.Attenuation
