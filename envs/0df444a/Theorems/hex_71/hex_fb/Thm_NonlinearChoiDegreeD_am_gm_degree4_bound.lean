-- Prove2me | Theorems.hex_71.hex_fb.Thm_NonlinearChoiDegreeD_am_gm_degree4_bound
-- name    : NonlinearChoiDegreeD.am_gm_degree4_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:12:46.918227+00:00
-- url     : https://prove2.me/theorems/71fba6c4-4d4a-5ad4-8bc6-f7b1db63da43
-- title:
--   Am gm degree4 bound: Exact degree-4 eigenvalue bound (Theorem 3.1, d=4):
-- statement:
--   Exact degree-4 eigenvalue bound (Theorem 3.1, d=4):
--       for all integers `0 <= b <= a`, `256 * b * (a^3 - b^3) <= 27 * (a + b)^4`
--       (since `x*(1-x)^3 <= 27/256` with equality at `x = 1/4`, `a = 3*b`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlinearChoiDegreeD.am_gm_degree4_bound` from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L138-L161

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.am_gm_degree4_bound (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    256 * b * (a * a * a - b * b * b) ≤ 27 * (a + b) * (a + b) * (a + b) * (a + b) := by sorry
