-- Prove2me | Theorems.hex_58.hex_13.Thm_AMPLowDeg_RankOne_scalarF_hasDerivAt_pos
-- name    : AMPLowDeg.RankOne.scalarF_hasDerivAt_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:45.845151+00:00
-- url     : https://prove2.me/theorems/58139f9e-3261-5cf3-afa4-7a53dfa186d7
-- title:
--   Derivative of the scalar overlap function
-- statement:
--   For a prior $\pi$ with all moments finite and every $s>0$, $F(s)=\mathbb E[\eta_s(s\Theta+\sqrt sZ)^2]$ is differentiable at $s$ with
--
--   $$F'(s)=\mathbb E\big[\eta_s'(s\Theta+\sqrt sZ)^2\big],$$
--
--   where $\eta_s'$ is the derivative of the posterior mean in the field variable. This is the second identity of (A.2) (Guo–Wu–Shamai–Verdú, Proposition 9).
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Section A.4, eq. (A.2), p. 24

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem scalarF_hasDerivAt_pos (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (s : ℝ) (hs : 0 < s) : HasDerivAt (scalarF π)
      (∫ p, (deriv (eta π s) (s * p.1 + Real.sqrt s * p.2)) ^ 2 ∂(π.prod (gaussianReal 0 1))) s := by sorry

end AMPLowDeg.RankOne
