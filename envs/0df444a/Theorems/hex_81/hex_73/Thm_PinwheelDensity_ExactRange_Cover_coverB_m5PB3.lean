-- Prove2me | Theorems.hex_81.hex_73.Thm_PinwheelDensity_ExactRange_Cover_coverB_m5PB3
-- name    : PinwheelDensity.ExactRange.Cover.coverB_m5PB3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T21:43:14.271364+00:00
-- url     : https://prove2.me/theorems/8173e91c-af04-5339-bce3-55e84811a611
-- title:
--   balanced ten-task potential domain for $(m,B)=(5,13/15)$ — region m5PB3
-- statement:
--   Let $B=13/15$, $m=5$, and let $R$ be the region of the statement. Every sorted ten-task density vector $d\in R$ with $\tfrac1m\ge d_1\ge\dots\ge d_{10}>0$, potential
--   $$
--   \sum_{i=1}^{9} d_i\le B,
--   $$
--   and which is *balanced*, $d_1<2d_9$, has RatSchedulable reciprocals.
--
--   Folding the two smallest tasks of a balanced instance would create a task of density $2d_9>d_1$. That can leave the nine-task domain, so balanced ten-task instances are covered directly by periodic schedules. This is one piece of that covering.
--
--   **Formalization Note** `Covered S ⟨10, Bn, Bd, true⟩ R`, where $S(r)$ = "if $1/r_1<2\cdot(1/r_9)$ then $r$ is RatSchedulable".
-- source:
--   Fujiwara–Gutowski–Ouchi–Wolff (mission resource 885), Section 3, Lemmas 5–6 and 11–12 (domain covering by periodic schedules); Arisan (paper 387), Theorems 1.2–1.3, Lemma C.1

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

theorem coverB_m5PB3 :
    Covered (fun r : List ℚ => (r.map fun x => 1 / x).headD 0 < 2 * (r.map fun x => 1 / x).getD 8 0 → RatSchedulable r)
    ⟨10, 13, 15, true⟩
    [(⟨13, 100, true⟩, ⟨7, 50, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)] := by sorry

end PinwheelDensity.ExactRange.Cover
