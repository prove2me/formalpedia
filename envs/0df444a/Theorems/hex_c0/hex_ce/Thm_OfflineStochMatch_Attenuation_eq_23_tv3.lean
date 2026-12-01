-- Prove2me | Theorems.hex_c0.hex_ce.Thm_OfflineStochMatch_Attenuation_eq_23_tv3
-- name    : OfflineStochMatch.Attenuation.eq_23_tv3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:45:27.847123+00:00
-- url     : https://prove2.me/theorems/c0cea500-30a8-57fa-8eac-4430375b4787
-- title:
--   Eq. (23) at $t_v=3$: $\tilde a(y_e)\int_0^1 (1+x)e^{-x(2-y_e)}\,(1+2x+2x^2)e^{-x(3-y_e)}\,dx\ge\beta^*$
-- statement:
--   Let $\tilde a$ be the exponential attenuation function $\tilde a(z)=e^{-z/2}$ or the linear one $\tilde a(z)=1-z/2$ (Definition 4 with $\alpha=1/2$), and let
--
--   $$\beta^*=\int_0^1\left(e^{-2x}+xe^{-2x}\right)^2dx\approx 0.3828 .$$
--
--   Then for every $y_e\in[0,1]$,
--
--   $$\tilde a(y_e)\int_0^1\left(e^{-x(2-y_e)}+x\,e^{-x(2-y_e)}\right)\left(e^{-x(3-y_e)}\,(1+2x+2x^2)\right)dx\;\ge\;\beta^* .$$
--
--   This is the lower bound (23) of the source in the case $t_u=2$, $t_v=3$, evaluated with $y(E_1(v))=1-y_e$. The first factor is the Poisson lower envelope $e^{-x(1-y_e)}\Pr[\mathrm{Pois}(x)<2]$ of the one-sided safety probability at an endpoint of patience $2$. The second factor is the envelope $e^{-x(1-y_e)}\Pr[\mathrm{Pois}(2x)<3]$ at an endpoint of patience $3$. The inequality says that the pair $(2,3)$ of patiences already guarantees the target ratio $\beta^*$.
--
--   **Formalization Note** The minimum of the left-hand side over $y_e\in[0,1]$ exceeds $\beta^*$ by about $0.0012$.
-- source:
--   Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, §3.2.2 p. 15, eq. (23) with t_v = 3 and y(E_1(v)) = 1 - y_e (so x_{v,c} = 1), and the numerical claim that (23) is ≥ 0.383 > β* at t_v = 3

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting

namespace OfflineStochMatch.Attenuation

theorem eq_23_tv3 (aT : ℝ → ℝ) (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2))
    (ye : ℝ) (hye : ye ∈ Set.Icc (0 : ℝ) 1) :
    betaStar ≤ aT ye * ∫ x in (0 : ℝ)..1,
      (Real.exp (-(x * (2 - ye))) + x * Real.exp (-(x * (2 - ye)))) *
        (Real.exp (-(x * (3 - ye))) * (1 + 2 * x + 2 * x ^ 2)) := by sorry

end OfflineStochMatch.Attenuation
