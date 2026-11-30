-- Prove2me | Theorems.hex_7a.hex_a4.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D9p7_c336
-- name    : PinwheelDensity.ExactRange.Cover.cover_m5D9p7_c336
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T21:58:15.76289+00:00
-- url     : https://prove2.me/theorems/7aa462d2-6be9-5bb2-be20-ec6aafa8c193
-- title:
--   density domain $\mathcal D^{(5)}_{9}$, density $\le 13/15$ — piece m5D9p7_c336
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

theorem cover_m5D9p7_c336 :
    Covered RatSchedulable
    ⟨9, 13, 15, false⟩
    [(⟨303, 1600, true⟩, ⟨19, 100, false⟩), (⟨5, 33, true⟩, ⟨1, 5, false⟩), (⟨1, 7, false⟩, ⟨1, 5, false⟩), (⟨1, 14, true⟩, ⟨5, 44, false⟩), (⟨3, 70, true⟩, ⟨11, 112, false⟩), (⟨17, 264, true⟩, ⟨1, 5, false⟩), (⟨5, 126, true⟩, ⟨5, 78, false⟩), (⟨71, 2220, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 91, false⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
