-- Prove2me | Theorems.hex_c5.hex_0e.Thm_PinwheelDensity_ExactRange_Cover_cover_m4D9_c301
-- name    : PinwheelDensity.ExactRange.Cover.cover_m4D9_c301
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:02:51.023549+00:00
-- url     : https://prove2.me/theorems/c50eadd1-26cf-5bec-8c0d-e82697f8299d
-- title:
--   density domain $\mathcal D^{(4)}_{9}$, density $\le 17/20$ — piece m4D9_c301
-- statement:
--   Let $n=9$, $m=4$, $B=17/20$, and let $R$ be the region of the statement (lower and upper bounds for each coordinate, all within $(0,1/m]$). Every sorted density vector $d$ with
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

theorem cover_m4D9_c301 :
    Covered RatSchedulable
    ⟨9, 17, 20, false⟩
    [(⟨5, 24, true⟩, ⟨1, 4, false⟩), (⟨8, 63, true⟩, ⟨2, 13, false⟩), (⟨0, 1, true⟩, ⟨1, 9, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨8, 97, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 13, false⟩), (⟨7, 124, true⟩, ⟨1, 4, false⟩), (⟨0, 1, true⟩, ⟨1, 97, false⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
