-- Prove2me | Theorems.hex_bf.hex_d2.Thm_AMPLowDeg_RankOne_herm_orthonormal
-- name    : AMPLowDeg.RankOne.herm_orthonormal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:27:12.539229+00:00
-- url     : https://prove2.me/theorems/bfd2e251-80a5-5527-a022-f3e37ee5b1e8
-- title:
--   Orthonormality of the normalized Hermite polynomials
-- statement:
--   Let $h_k=\mathrm{He}_k/\sqrt{k!}$ be the orthonormal probabilists' Hermite polynomials. For $y\sim\mathcal N(0,1)$ and all $j,k\ge0$,
--
--   $$\mathbb E[h_j(y)h_k(y)]=\mathbf 1\{j=k\}.$$
--
--   This orthonormality underlies the Bessel inequalities in Sections 3, 4 and 6.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Section 2 (p. 6) and proofs of Lemmas 2.1, 2.4, 6.1

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem herm_orthonormal (j k : ℕ) :
    ∫ y, hermNorm j y * hermNorm k y ∂(gaussianReal 0 1) = if j = k then 1 else 0 := by sorry

end AMPLowDeg.RankOne
