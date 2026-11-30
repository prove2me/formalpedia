-- Prove2me | Theorems.hex_85.hex_20.Thm_AMPLowDeg_RankOne_eq_a_2c
-- name    : AMPLowDeg.RankOne.eq_a_2c
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:39.650894+00:00
-- url     : https://prove2.me/theorems/8520d318-4d68-5110-be1a-83c8301f1622
-- title:
--   I–MMSE and MMSE-derivative identities
-- statement:
--   For a prior with $\mathbb E\Theta\neq0$ and all moments finite, with mutual information in nats and $F(s)=\mathbb E[\eta_s(s\Theta+\sqrt sZ)^2]$, $F(0)=(\mathbb E\Theta)^2$:
--
--   1. $I_\pi'(s)=\tfrac12(m_2-F(s))$ for $s>0$;
--   2. $F'(s)=\mathbb E[\eta_s'(s\Theta+\sqrt sZ)^2]$ for $s>0$;
--   3. $F$ is right-continuous at $0$;
--   4. $I_\pi$ has right derivative $\tfrac12(m_2-F(0))$ at $0$.
--
--   This is (A.2) without the smoothness of $F$ on $(0,\infty)$.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Section A.4, eq. (A.2), p. 24

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem eq_a_2c (π : Measure ℝ) [IsProbabilityMeasure π] (hmean : mean π ≠ 0)
    (hmom : AllMomentsFinite π) :
    (∀ s : ℝ, 0 < s → HasDerivAt (MI π) ((m2 π - scalarF π s) / 2) s) ∧
    (∀ s : ℝ, 0 < s → HasDerivAt (scalarF π)
      (∫ p, (deriv (eta π s) (s * p.1 + Real.sqrt s * p.2)) ^ 2 ∂(π.prod (gaussianReal 0 1))) s) ∧
    ContinuousWithinAt (scalarF π) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (MI π) ((m2 π - scalarF π 0) / 2) (Set.Ici 0) 0 := by sorry

end AMPLowDeg.RankOne
