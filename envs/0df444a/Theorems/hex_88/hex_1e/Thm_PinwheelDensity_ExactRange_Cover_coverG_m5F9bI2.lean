-- Prove2me | Theorems.hex_88.hex_1e.Thm_PinwheelDensity_ExactRange_Cover_coverG_m5F9bI2
-- name    : PinwheelDensity.ExactRange.Cover.coverG_m5F9bI2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:35:16.819646+00:00
-- url     : https://prove2.me/theorems/881e7ed1-90f1-5149-af3e-6aaf1f0330ce
-- title:
--   nine-task fold domain (second-entry bound) for $(m,B)=(5,13/15)$ — region m5F9bI2
-- statement:
--   Let $B=13/15$, $m=5$, and let $R$ be the region of the statement (coordinatewise bounds within $(0,1/m]$). Every sorted density vector $d\in R$ with $d_1\ge\dots\ge d_9>0$ satisfying
--   $$
--   \sum_{i=1}^{8} d_i\le B\qquad\text{and}\qquad\sum_{i=1}^{9}d_i\le B+\tfrac12 d_2
--   $$
--   has RatSchedulable reciprocals.
--
--   These conditions hold for the nine-task instance obtained by folding the two smallest tasks of a ten-task instance of potential at most $B$ whenever the folded density $2d_9$ does not exceed the largest density. Then the folded task and the original largest task are the two largest entries, so the folded density is at most $d_2$. This statement is one piece of the nine-task covering used for the guarantee $S(m,B)$.
--
--   **Formalization Note** `Covered S ⟨9, Bn, Bd, true⟩ R` (potential domain), where $S(r)$ = "if $\sum_i 1/r_i\le B+\tfrac12(1/r_2)$ then $r$ is RatSchedulable" (`List.getD 1 0` is the second entry).
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3, Lemmas 5–6 and 11–12 (domain covering by periodic schedules); Arisan (paper 387), Theorems 1.2–1.3, Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem coverG_m5F9bI2 :
    Covered (fun r : List ℚ => (r.map fun x => 1 / x).sum ≤ ((13 : ℕ) : ℚ) / ((15 : ℕ) : ℚ) + (r.map fun x => 1 / x).getD 1 0 / 2 → RatSchedulable r)
    ⟨9, 13, 15, true⟩
    [(⟨3, 25, true⟩, ⟨13, 100, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
