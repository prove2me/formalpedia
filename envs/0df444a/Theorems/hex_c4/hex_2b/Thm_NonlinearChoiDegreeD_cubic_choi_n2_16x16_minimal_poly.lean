-- Prove2me | Theorems.hex_c4.hex_2b.Thm_NonlinearChoiDegreeD_cubic_choi_n2_16x16_minimal_poly
-- name    : NonlinearChoiDegreeD.cubic_choi_n2_16x16_minimal_poly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:14:00.985853+00:00
-- url     : https://prove2.me/theorems/c42b1864-fb47-53c9-966e-59b44a785c42
-- title:
--   Cubic choi n2 16x16 minimal poly (ARR-2026-1S5Q3AY1B588JV9H)
-- statement:
--   Formalized theorem `NonlinearChoiDegreeD.cubic_choi_n2_16x16_minimal_poly` from **Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds** (`ARR-2026-1S5Q3AY1B588JV9H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L388-L392

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.cubic_choi_n2_16x16_minimal_poly :
    let P1 := mat16Mul cubicC3N2 (mat16Shift cubicC3N2 (-8))
    let P2 := mat16Mul (mat16Shift cubicC3N2 1) (mat16Shift cubicC3N2 3)
    ∀ r c : Fin 16, mat16Mul P1 P2 r c = 0 := by sorry
