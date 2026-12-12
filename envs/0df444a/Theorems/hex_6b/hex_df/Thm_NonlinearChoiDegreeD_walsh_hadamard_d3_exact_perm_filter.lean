-- Prove2me | Theorems.hex_6b.hex_df.Thm_NonlinearChoiDegreeD_walsh_hadamard_d3_exact_perm_filter
-- name    : NonlinearChoiDegreeD.walsh_hadamard_d3_exact_perm_filter
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:12:24.283584+00:00
-- url     : https://prove2.me/theorems/6bdfb32e-da70-573e-853a-0d3183e1b421
-- title:
--   Walsh hadamard d3 exact perm filter (ARR-2026-1S5Q3AY1B588JV9H)
-- statement:
--   Formalized theorem `NonlinearChoiDegreeD.walsh_hadamard_d3_exact_perm_filter` from **Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds** (`ARR-2026-1S5Q3AY1B588JV9H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L104-L107

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.walsh_hadamard_d3_exact_perm_filter :
    ∀ a b c : Fin 3,
      whWeight 3 [a.val, b.val, c.val] = if isPerm 3 [a.val, b.val, c.val] then 4 else 0 := by sorry
