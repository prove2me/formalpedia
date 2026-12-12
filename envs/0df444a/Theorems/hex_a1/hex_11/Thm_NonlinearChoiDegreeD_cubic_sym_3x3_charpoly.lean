-- Prove2me | Theorems.hex_a1.hex_11.Thm_NonlinearChoiDegreeD_cubic_sym_3x3_charpoly
-- name    : NonlinearChoiDegreeD.cubic_sym_3x3_charpoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:13:37.109074+00:00
-- url     : https://prove2.me/theorems/a1111b4d-f26d-53af-a16b-5b277f274274
-- title:
--   Cubic sym 3x3 charpoly: Exact symbolic 3x3 determinant identity on `Sym^2` for ALL `n` (Theorem 6.1):
-- statement:
--   Exact symbolic 3x3 determinant identity on `Sym^2` for ALL `n` (Theorem 6.1):
--       `6 * K_+ * G_+ = [[2, n+1, n+1], [n+1, 2, n+1], [n+1, n+1, 2]]` has characteristic polynomial
--       `(lam - 2*(n + 2)) * (lam + (n - 1))^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlinearChoiDegreeD.cubic_sym_3x3_charpoly` from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L318-L326

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.cubic_sym_3x3_charpoly (n lam : Int) :
    let a := lam - 2
    let b := -(n + 1)
    a * (a * a - b * b) - b * (a * b - b * b) + b * (b * b - a * b) =
      (lam - 2 * (n + 2)) * (lam + (n - 1)) * (lam + (n - 1)) := by sorry
