-- Prove2me | Theorems.hex_9d.hex_0c.Thm_PeskirShiryaev_AmericanPut_lower_function
-- name    : PeskirShiryaev.AmericanPut.lower_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:09.318627+00:00
-- url     : https://prove2.me/theorems/9d0cacb6-13ab-59ac-b9f6-83e59ccf84df
-- title:
--   The drifted Brownian motion goes below zero immediately
-- statement:
--   Throughout, $B$ is the model's standard Brownian motion (continuous paths, natural filtration $(\mathcal F_s)_{s\ge0}$), $r,\sigma,K,T>0$, $\gamma=r-\sigma^2/2$, $X^x_s=x\exp(\sigma B_s+\gamma s)$ is the geometric Brownian stock, $G(x)=(K-x)^+$ is the put payoff, and $V(t,x)=\sup_{0\le\tau\le T-t}E[e^{-r\tau}G(X^x_\tau)]$ is the stopping value (supremum over stopping times of the natural filtration). For every $h>0$,
--
--   $$P\big(X^1_u\ge 1\ \text{ for all } 0\le u\le h\big)=0,$$
--
--   i.e. almost surely the path $\sigma B_u+\gamma u$ takes a negative value on $(0,h]$. This is the statement that $s\mapsto-\gamma s/\sigma$ is a lower function of $B$ at zero, used on p. 382 to show that the optimal stopping times $\tau_\varepsilon$ in the proof of smooth fit tend to zero.
-- source:
--   Goran Peskir and Albert N. Shiryaev, Optimal Stopping and Free-Boundary Problems, Birkhäuser 2006, https://doi.org/10.1007/978-3-7643-7390-0, Section 25.2, proof of smooth fit (25.2.17)-(25.2.18), p. 382

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

namespace PeskirShiryaev.AmericanPut

theorem lower_function {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (h : ℝ≥0) (hh : 0 < h) :
    M.P {ω | ∀ u : ℝ≥0, u ≤ h → 1 ≤ M.stock 1 u ω} = 0 := by sorry

end PeskirShiryaev.AmericanPut
