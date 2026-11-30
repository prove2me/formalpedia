-- Prove2me | Theorems.hex_a1.hex_ca.Thm_ZCDPtoGDP_Sharp_Aux_bern_renyi_logit
-- name    : ZCDPtoGDP.Sharp.Aux.bern_renyi_logit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:01.964559+00:00
-- url     : https://prove2.me/theorems/a1cad894-ba3c-5a2a-8ee2-893b61801569
-- title:
--   Bernoulli Rényi divergence in log-odds coordinates
-- statement:
--   Let $\sigma(t)=(1+e^{-t})^{-1}$ and $h(s)=\log\cosh(s/2)$. For all real $u,v$ and every order $\eta>1$,
--   $$D_\eta(\mathrm{Bern}(\sigma(u))\,\|\,\mathrm{Bern}(\sigma(v)))=\frac{h(\eta u+(1-\eta)v)-\eta h(u)-(1-\eta)h(v)}{\eta-1}.$$
--
--   This is eq. (12) of the paper: in log-odds coordinates the Bernoulli Rényi divergence is a second difference of the even convex function $h$.
-- source:
--   Chen, Pandey, Awan, Optimal Conversion from Zero-Concentrated to Gaussian Differential Privacy, STOC 2027 submission #235, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/235.pdf, App. B.2, eq. (12), p. 15

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZCDPtoGDP.Sharp.Aux
open ZCDPtoGDP.Sharp

theorem bern_renyi_logit (u v η : ℝ) (hη : 1 < η) :
    renyiDiv η (bern (Real.sigmoid u)) (bern (Real.sigmoid v)) =
      (((hFun (η * u + (1 - η) * v) - η * hFun u - (1 - η) * hFun v) / (η - 1) : ℝ) : EReal) := by sorry

end ZCDPtoGDP.Sharp.Aux
