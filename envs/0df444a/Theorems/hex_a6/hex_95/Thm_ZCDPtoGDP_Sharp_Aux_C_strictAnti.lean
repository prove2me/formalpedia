-- Prove2me | Theorems.hex_a6.hex_95.Thm_ZCDPtoGDP_Sharp_Aux_C_strictAnti
-- name    : ZCDPtoGDP.Sharp.Aux.C_strictAnti
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:07.855628+00:00
-- url     : https://prove2.me/theorems/a695f1e4-1af5-599e-903d-8dcaa07f35b8
-- title:
--   The function $C$ of Lemma 17 is strictly decreasing
-- statement:
--   For $u>0$ let
--   $$C(u)=\Big(\frac1{4u^2}+\frac{\cosh u}{2u\sinh u}-\frac3{4\sinh^2u}\Big)\,u\coth(u/2).$$
--   Then $C$ is strictly decreasing on $(0,\infty)$.
--
--   In the proof of Lemma 17, $C=(s'-\kappa'+\kappa(s-\kappa))/w^2$ with $s(u)=\tanh(u/2)$, $\kappa=\frac12(1/u-1/\sinh u)$ and $w(u)^2=\tanh(u/2)/u$; the paper writes $C(u)=\coth(u/2)B(u)/4$ with $B(u)=1/u+2\coth u-3u/\sinh^2u$, and shows $C'(u)=-\frac{\coth(u/2)}{4u^2\sinh^3u}H(u)$ where $H(u)=\sinh^3u+u\sinh^2u+u^2(5+2\cosh u)\sinh u-3u^3(2\cosh u+1)>0$ by a power-series argument.
-- source:
--   Chen, Pandey, Awan, Optimal Conversion from Zero-Concentrated to Gaussian Differential Privacy, STOC 2027 submission #235, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/235.pdf, proof of Lemma 17, pp. 17–18 ("C is strictly decreasing on (0,∞)", via H(u)>0)

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZCDPtoGDP.Sharp.Aux
open ZCDPtoGDP.Sharp

theorem C_strictAnti :
    StrictAntiOn (fun u : ℝ => (1 / (4 * u ^ 2) + Real.cosh u / (2 * u * Real.sinh u) -
        3 / (4 * Real.sinh u ^ 2)) * (u * Real.cosh (u / 2) / Real.sinh (u / 2)))
      (Set.Ioi 0) := by sorry

end ZCDPtoGDP.Sharp.Aux
