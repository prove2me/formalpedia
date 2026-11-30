-- Prove2me | Theorems.hex_4b.hex_14.Thm_EthierKurtz_SMI_mixing_cov_bound
-- name    : EthierKurtz.SMI.mixing_cov_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:36:11.203+00:00
-- url     : https://prove2.me/theorems/4b14c721-23b4-54f6-9382-4782126f8c83
-- title:
--   Covariance inequality for the $L^p$ mixing coefficient
-- statement:
--   Let $(Y_k)_{k\in\mathbb Z}$ be real random variables on a probability space $(\Omega,\mathcal F,P)$, let $\delta>0$, $r=2+\delta$ and $p=\frac{2+\delta}{1+\delta}$ (the Hölder conjugate of $r$). Let $\mathcal F_0=\sigma(Y_k:k\le0)$ and let $\varphi_p(l)$ be the $L^p$ mixing coefficient between $\mathcal F_0$ and $\sigma(Y_k:k\ge l)$. If $Z$ is $\mathcal F_0$-measurable with $Z\in L^r$ and $Y_l\in L^r$ for some $l\ge0$, then
--
--   $$
--   \big|E[ZY_l]-E[Z]\,E[Y_l]\big|\le 4\Big(1+\frac1\delta\Big)\,\|Z\|_r\,\|Y_l\|_r\,\varphi_p(l)^{\delta/(1+\delta)} .
--   $$
--
--   This is the basic estimate by which the summability hypothesis $\sum_m\varphi_p(m)^{\delta/(1+\delta)}<\infty$ of Theorem 3.1 controls covariances, conditional expectations of future observations given the past, and the error of martingale approximations.
-- source:
--   Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 7, Sec. 2 (mixing coefficients (2.3) and the covariance estimates of Proposition 2.6), used in the proof of Theorem 3.1, pp. 345–351

import Mathlib
import Definitions.hex_03.hex_f0.Def_EthierKurtz_stationaryLpMixing

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem mixing_cov_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℤ → Ω → ℝ) (hY : ∀ k, Measurable (Y k)) (δ : ℝ) (hδ : 0 < δ) (l : ℕ)
    (hYl : MemLp (Y l) (ENNReal.ofReal (2 + δ)) P) (Z : Ω → ℝ)
    (hZ : Measurable[⨆ k : {k : ℤ // k ≤ 0}, MeasurableSpace.comap (Y k.val) inferInstance] Z)
    (hZm : MemLp Z (ENNReal.ofReal (2 + δ)) P) :
    |∫ ω, Z ω * Y l ω ∂P - (∫ ω, Z ω ∂P) * ∫ ω, Y l ω ∂P| ≤
      4 * (1 + 1 / δ) * (eLpNorm Z (ENNReal.ofReal (2 + δ)) P).toReal *
        (eLpNorm (Y l) (ENNReal.ofReal (2 + δ)) P).toReal *
        ((stationaryLpMixing P Y ((2 + δ) / (1 + δ)) l).toReal) ^ (δ / (1 + δ)) := by sorry

end EthierKurtz.SMI
