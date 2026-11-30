-- Prove2me | Theorems.hex_bd.hex_11.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D9p7_c333
-- name    : PinwheelDensity.ExactRange.Cover.cover_m5D9p7_c333
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T21:58:27.399238+00:00
-- url     : https://prove2.me/theorems/bd11becf-c88c-4f1e-87c4-07fdab90e31a
-- title:
--   density domain $\mathcal D^{(5)}_{9}$, density $\le 13/15$ — piece m5D9p7_c333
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

theorem cover_m5D9p7_c333 :
    Covered RatSchedulable
    ⟨9, 13, 15, false⟩
    [(⟨303, 1600, true⟩, ⟨19, 100, false⟩), (⟨17, 126, true⟩, ⟨1, 5, false⟩), (⟨4, 31, true⟩, ⟨1, 5, false⟩), (⟨1, 10, true⟩, ⟨1, 5, false⟩), (⟨63, 640, true⟩, ⟨1, 8, true⟩), (⟨5, 63, true⟩, ⟨1, 5, false⟩), (⟨1, 24, true⟩, ⟨5, 52, false⟩), (⟨0, 1, true⟩, ⟨71, 2220, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
