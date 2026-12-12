-- Prove2me | Theorems.hex_b4.hex_3c.Thm_NonlinearChoiDegreeD_am_gm_degree3_one_eighth
-- name    : NonlinearChoiDegreeD.am_gm_degree3_one_eighth
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:14:31.680811+00:00
-- url     : https://prove2.me/theorems/b43cec64-8087-575e-9b03-6adf8a4bc91b
-- title:
--   Am gm degree3 one eighth: Exact degree-3 eigenvalue AM-GM bound (Theorem 3.1, d=3):
-- statement:
--   Exact degree-3 eigenvalue AM-GM bound (Theorem 3.1, d=3):
--       for all integers `0 <= b <= a`, `8 * b * (a^2 - b^2) <= (a + b)^3` (proving `kappa_3 = 1/8`!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlinearChoiDegreeD.am_gm_degree3_one_eighth` from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L129-L136

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.am_gm_degree3_one_eighth (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    8 * b * (a * a - b * b) ≤ (a + b) * (a + b) * (a + b) := by sorry
