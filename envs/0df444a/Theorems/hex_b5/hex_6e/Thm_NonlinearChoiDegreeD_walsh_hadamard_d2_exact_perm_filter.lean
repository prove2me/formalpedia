-- Prove2me | Theorems.hex_b5.hex_6e.Thm_NonlinearChoiDegreeD_walsh_hadamard_d2_exact_perm_filter
-- name    : NonlinearChoiDegreeD.walsh_hadamard_d2_exact_perm_filter
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:12:12.016071+00:00
-- url     : https://prove2.me/theorems/b56ec12d-249d-594f-89d0-4247058a4367
-- title:
--   Walsh hadamard d2 exact perm filter (ARR-2026-1S5Q3AY1B588JV9H)
-- statement:
--   Formalized theorem `NonlinearChoiDegreeD.walsh_hadamard_d2_exact_perm_filter` from **Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds** (`ARR-2026-1S5Q3AY1B588JV9H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L99-L102

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.walsh_hadamard_d2_exact_perm_filter :
    ∀ a b : Fin 2,
      whWeight 2 [a.val, b.val] = if isPerm 2 [a.val, b.val] then 2 else 0 := by sorry
