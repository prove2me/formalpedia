-- Prove2me | Theorems.hex_78.hex_76.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D9p4_c83
-- name    : PinwheelDensity.ExactRange.Cover.cover_m5D9p4_c83
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:52:09.614468+00:00
-- url     : https://prove2.me/theorems/7876f5d2-6388-5dbf-ac10-14e7bb506de0
-- title:
--   density domain $\mathcal D^{(5)}_{9}$, density $\le 13/15$ — piece m5D9p4_c83
-- statement:
--   Let $n=9$, $m=5$, $B=13/15$, and let $R$ be the region of the statement (lower and upper bounds for each coordinate, all within $(0,1/m]$). Every sorted density vector $d$ with
--   $$
--   d_1\ge d_2\ge\dots\ge d_n>0,\qquad \sum_{i=1}^n d_i\le B,\qquad d\in R,
--   $$
--   has RatSchedulable reciprocals $(1/d_1,\dots,1/d_n)$.
--
--   This is one piece of the covering of the density domain $\mathcal D^{(m)}_n$ by finitely many periodic schedules. That covering shows that real-valued instances of dimension $n$ with all periods at least $m$ and density at most $B$ are schedulable (the density-domain lemmas of resource 885, Lemmas 5 and 11, for these parameters).
--
--   **Formalization Note** `Covered RatSchedulable ⟨n, Bn, Bd, false⟩ R`.
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3, Lemmas 5–6 and 11–12 (domain covering by periodic schedules); Arisan (paper 387), Theorems 1.2–1.3, Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem cover_m5D9p4_c83 :
    Covered RatSchedulable
    ⟨9, 13, 15, false⟩
    [(⟨63, 400, true⟩, ⟨253, 1600, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨67, 588, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨5, 54, true⟩, ⟨80, 729, false⟩), (⟨11, 124, true⟩, ⟨1, 5, false⟩), (⟨1, 15, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨3, 56, false⟩), (⟨0, 1, true⟩, ⟨1, 24, false⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
