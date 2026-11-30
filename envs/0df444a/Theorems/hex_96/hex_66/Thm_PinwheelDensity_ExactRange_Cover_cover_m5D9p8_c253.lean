-- Prove2me | Theorems.hex_96.hex_66.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D9p8_c253
-- name    : PinwheelDensity.ExactRange.Cover.cover_m5D9p8_c253
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:52:11.332445+00:00
-- url     : https://prove2.me/theorems/9666d46a-1b82-54b5-86e3-f15a1927a3db
-- title:
--   density domain $\mathcal D^{(5)}_{9}$, density $\le 13/15$ — piece m5D9p8_c253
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

theorem cover_m5D9p8_c253 :
    Covered RatSchedulable
    ⟨9, 13, 15, false⟩
    [(⟨39, 200, true⟩, ⟨313, 1600, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨53, 396, true⟩, ⟨1, 5, false⟩), (⟨1, 15, true⟩, ⟨3, 28, false⟩), (⟨0, 1, true⟩, ⟨43, 432, false⟩), (⟨1, 15, false⟩, ⟨1, 5, false⟩), (⟨3, 92, true⟩, ⟨11, 168, false⟩), (⟨19, 552, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 47, false⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
