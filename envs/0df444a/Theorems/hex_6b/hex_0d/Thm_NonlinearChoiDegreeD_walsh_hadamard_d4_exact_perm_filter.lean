-- Prove2me | Theorems.hex_6b.hex_0d.Thm_NonlinearChoiDegreeD_walsh_hadamard_d4_exact_perm_filter
-- name    : NonlinearChoiDegreeD.walsh_hadamard_d4_exact_perm_filter
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:12:32.377532+00:00
-- url     : https://prove2.me/theorems/6b0df6e7-e1d7-5eb3-aac5-ea53f698d8eb
-- title:
--   Walsh hadamard d4 exact perm filter (ARR-2026-1S5Q3AY1B588JV9H)
-- statement:
--   Formalized theorem `NonlinearChoiDegreeD.walsh_hadamard_d4_exact_perm_filter` from **Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds** (`ARR-2026-1S5Q3AY1B588JV9H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L109-L113

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.walsh_hadamard_d4_exact_perm_filter :
    ∀ a b c e : Fin 4,
      whWeight 4 [a.val, b.val, c.val, e.val] =
        if isPerm 4 [a.val, b.val, c.val, e.val] then 8 else 0 := by sorry
