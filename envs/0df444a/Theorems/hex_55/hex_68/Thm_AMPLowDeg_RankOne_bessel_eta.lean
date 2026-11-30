-- Prove2me | Theorems.hex_55.hex_68.Thm_AMPLowDeg_RankOne_bessel_eta
-- name    : AMPLowDeg.RankOne.bessel_eta
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:29:01.629129+00:00
-- url     : https://prove2.me/theorems/556843e2-9f0d-49a6-963b-8dfa40a46828
-- title:
--   Hermite–Bessel bound for the tree coefficients
-- statement:
--   Let $s>0$, $H=s\Theta+\sqrt sZ$ and $a_k=\mathbb E\big[(\mathbb E[\eta_s^{(k)}(H)\mid\Theta])^2\big]$. For every $m\ge0$,
--
--   $$\sum_{k=0}^m\frac{s^k a_k}{k!}\le\mathbb E[\eta_s(H)^2].$$
--
--   This is (4.8) before the fixed-point identity $\mathbb E[\eta(H)^2]=q_{\mathrm{AMP}}$ is used: Gaussian integration by parts gives $\mathbb E[\eta(H)h_k(Z)\mid\Theta]=s^{k/2}\mathbb E[\eta^{(k)}(H)\mid\Theta]/\sqrt{k!}$, and Bessel's inequality concludes.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, proof of Lemma 2.4, eq. (4.8), p. 13

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem bessel_eta (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (s : ℝ) (hs : 0 < s) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), s ^ k * aCoef π s k / (k.factorial : ℝ) ≤
      ∫ p, (eta π s (s * p.1 + Real.sqrt s * p.2)) ^ 2 ∂(π.prod (gaussianReal 0 1)) := by sorry

end AMPLowDeg.RankOne
