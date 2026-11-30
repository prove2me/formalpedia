-- Prove2me | Theorems.hex_d4.hex_b8.Thm_ZCDPtoGDP_Sharp_Aux_g_facts
-- name    : ZCDPtoGDP.Sharp.Aux.g_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:07.072322+00:00
-- url     : https://prove2.me/theorems/d4b8d252-17b2-5c79-acba-76ca39584966
-- title:
--   Properties of $g=\Phi^{-1}\circ\sigma$
-- statement:
--   Let $\sigma(t)=(1+e^{-t})^{-1}$ be the logistic function, $\Phi$ the standard normal CDF with density $\varphi$, and $g(t)=\Phi^{-1}(\sigma(t))$. Then:
--
--   1. $g(0)=0$ and $g$ is odd: $g(-u)=-g(u)$;
--   2. $g$ is strictly increasing and continuous, and $\Phi(g(u))=\sigma(u)$ for all $u$;
--   3. $g$ is differentiable with
--   $$g'(u)=\frac{\sigma(u)(1-\sigma(u))}{\varphi(g(u))};$$
--   4. $g$ is onto: for every real $z$, $g\big(\log\frac{\Phi(z)}{1-\Phi(z)}\big)=z$;
--   5. $g(u)\to\infty$ as $u\to\infty$.
--
--   These properties of the Gaussian separation map $g$ are used in Appendix B.2–B.3 to parametrize Bernoulli pairs by log-odds.
-- source:
--   Chen, Pandey, Awan, Optimal Conversion from Zero-Concentrated to Gaussian Differential Privacy, STOC 2027 submission #235, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/235.pdf, App. B.2, p. 15 ("g is odd ... with g'(s)=σ'(s)/φ(g(s))>0") and App. B.3, p. 16

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZCDPtoGDP.Sharp.Aux
open ZCDPtoGDP.Sharp

theorem g_facts :
    gFun 0 = 0 ∧ (∀ u : ℝ, gFun (-u) = - gFun u) ∧ StrictMono gFun ∧ Continuous gFun ∧
    (∀ u : ℝ, stdNormalCDF (gFun u) = Real.sigmoid u) ∧
    (∀ u : ℝ, HasDerivAt gFun (Real.sigmoid u * (1 - Real.sigmoid u) /
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(gFun u) ^ 2 / 2))) u) ∧
    (∀ z : ℝ, gFun (Real.log (stdNormalCDF z / (1 - stdNormalCDF z))) = z) ∧
    Tendsto gFun atTop atTop := by sorry

end ZCDPtoGDP.Sharp.Aux
