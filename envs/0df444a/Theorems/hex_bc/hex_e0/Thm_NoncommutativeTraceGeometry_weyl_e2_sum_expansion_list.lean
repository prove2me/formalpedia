-- Prove2me | Theorems.hex_bc.hex_e0.Thm_NoncommutativeTraceGeometry_weyl_e2_sum_expansion_list
-- name    : NoncommutativeTraceGeometry.weyl_e2_sum_expansion_list
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:12:38.371682+00:00
-- url     : https://prove2.me/theorems/bce01696-d39d-50af-bfd8-0164dee9b58e
-- title:
--   Weyl e2 sum expansion list (ARR-2026-5GEASVF4F98QS8D2)
-- statement:
--   Formalized theorem `NoncommutativeTraceGeometry.weyl_e2_sum_expansion_list` from **Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry** (`ARR-2026-5GEASVF4F98QS8D2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NoncommutativeTraceGeometry.lean` (`ARR-2026-5GEASVF4F98QS8D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Commutative Trace-Inequality, Araki-Lieb-Thirring, Golden-Thompson, and Operator-Mean Geometry", AIRR.SCIENCE record ARR-2026-5GEASVF4F98QS8D2, https://airr.science/papers/ARR-2026-5GEASVF4F98QS8D2/ — src/lean/NoncommutativeTraceGeometry.lean#L447-L453

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem NoncommutativeTraceGeometry.weyl_e2_sum_expansion_list :
    ∀ (xs : List Int), (sumInt xs) ^ 2 = sumSqInt xs + 2 * elemSym2 xs := by sorry
