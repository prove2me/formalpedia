-- Prove2me | Theorems.hex_a3.hex_09.Thm_PinwheelDensity_ExactRange_Cover_coverF_m4F9I5_c43
-- name    : PinwheelDensity.ExactRange.Cover.coverF_m4F9I5_c43
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:54:24.144128+00:00
-- url     : https://prove2.me/theorems/a309239e-7e45-593d-858f-c0794facac61
-- title:
--   nine-task fold domain for $(m,B)=(4,17/20)$ — piece m4F9I5_c43
-- statement:
--   Let $B=17/20$, $m=4$, and let $R$ be the region of the statement (coordinatewise bounds within $(0,1/m]$). Every sorted density vector $d\in R$ with $d_1\ge\dots\ge d_9>0$ satisfying
--   $$
--   \sum_{i=1}^{8} d_i\le B\qquad\text{and}\qquad\sum_{i=1}^{9}d_i\le B+\tfrac12 d_1
--   $$
--   has RatSchedulable reciprocals.
--
--   These two conditions hold for every instance obtained by one fold of a ten-task instance of potential at most $B$: the potential does not increase, and the density is at most $B$ plus half the folded density. This statement is one piece of the nine-task covering behind the guarantee $S(m,B)$.
--
--   **Formalization Note** `Covered S ⟨9, Bn, Bd, true⟩ R` (the potential domain), where $S(r)$ = "if $\sum_i 1/r_i\le B+\tfrac12(1/r_1)$ then $r$ is RatSchedulable".
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3, Lemmas 5–6 and 11–12 (domain covering by periodic schedules); Arisan (paper 387), Theorems 1.2–1.3, Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem coverF_m4F9I5_c43 :
    Covered (fun r : List ℚ => (r.map fun x => 1 / x).sum ≤ ((17 : ℕ) : ℚ) / ((20 : ℕ) : ℚ) + (r.map fun x => 1 / x).headD 0 / 2 → RatSchedulable r)
    ⟨9, 17, 20, true⟩
    [(⟨3, 20, false⟩, ⟨4, 25, false⟩), (⟨9, 77, true⟩, ⟨5, 39, false⟩), (⟨1, 9, false⟩, ⟨9, 71, false⟩), (⟨1, 10, true⟩, ⟨7, 60, false⟩), (⟨1, 10, true⟩, ⟨25, 231, false⟩), (⟨3, 35, true⟩, ⟨19, 212, false⟩), (⟨1, 17, true⟩, ⟨1, 4, false⟩), (⟨13, 212, true⟩, ⟨9, 112, false⟩), (⟨0, 1, true⟩, ⟨1, 4, false⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
