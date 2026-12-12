-- Prove2me | Theorems.hex_62.hex_34.Thm_NonlinearChoiDegreeD_cubic_skew_3x3_charpoly
-- name    : NonlinearChoiDegreeD.cubic_skew_3x3_charpoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:13:43.029204+00:00
-- url     : https://prove2.me/theorems/6234fd52-eae6-516f-9b27-92304dea6a09
-- title:
--   Cubic skew 3x3 charpoly: Exact symbolic 3x3 determinant identity on `Lambda^2` for ALL `n` (Theorem 6.1):
-- statement:
--   Exact symbolic 3x3 determinant identity on `Lambda^2` for ALL `n` (Theorem 6.1):
--       `6 * K_- * G_-` (after conjugation by `diag(1, -1, 1)`) equals
--       `[[-2, n-1, n-1], [n-1, -2, n-1], [n-1, n-1, -2]]`, with characteristic polynomial
--       `(lam - 2*(n - 2)) * (lam + (n + 1))^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlinearChoiDegreeD.cubic_skew_3x3_charpoly` from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L328-L337

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.cubic_skew_3x3_charpoly (n lam : Int) :
    let a := lam + 2
    let b := -(n - 1)
    a * (a * a - b * b) - b * (a * b - b * b) + b * (b * b - a * b) =
      (lam - 2 * (n - 2)) * (lam + (n + 1)) * (lam + (n + 1)) := by sorry
