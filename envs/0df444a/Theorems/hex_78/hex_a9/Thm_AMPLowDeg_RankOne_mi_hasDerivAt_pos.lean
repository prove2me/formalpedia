-- Prove2me | Theorems.hex_78.hex_a9.Thm_AMPLowDeg_RankOne_mi_hasDerivAt_pos
-- name    : AMPLowDeg.RankOne.mi_hasDerivAt_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:45.696201+00:00
-- url     : https://prove2.me/theorems/78a9e89b-d387-5f5d-9011-44e473706ab4
-- title:
--   I–MMSE identity at positive signal strength
-- statement:
--   For a prior $\pi$ with all moments finite and every $s>0$, the scalar-channel mutual information $I_\pi(s)=I(\Theta;\sqrt s\Theta+Z)$ (in nats) is differentiable at $s$ with
--
--   $$I_\pi'(s)=\tfrac12\big(m_2-F(s)\big),\qquad F(s)=\mathbb E\big[\eta_s(s\Theta+\sqrt sZ)^2\big].$$
--
--   This is the first identity of (A.2) (Guo–Shamai–Verdú).
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Section A.4, eq. (A.2), p. 24

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem mi_hasDerivAt_pos (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (s : ℝ) (hs : 0 < s) : HasDerivAt (MI π) ((m2 π - scalarF π s) / 2) s := by sorry

end AMPLowDeg.RankOne
