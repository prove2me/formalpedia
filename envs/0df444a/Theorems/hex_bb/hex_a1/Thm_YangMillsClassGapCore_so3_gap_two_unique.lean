-- Prove2me | Theorems.hex_bb.hex_a1.Thm_YangMillsClassGapCore_so3_gap_two_unique
-- name    : YangMillsClassGapCore.so3_gap_two_unique
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:29:53.356648+00:00
-- url     : https://prove2.me/theorems/bba1f895-9f6d-53ca-932f-9d00b4909645
-- title:
--   So3 gap two unique: Sharp SO(3) = SU(2)/{±I} gap (Proposition 5.4): only even labels `n = 2m`
-- statement:
--   Sharp SO(3) = SU(2)/{±I} gap (Proposition 5.4): only even labels `n = 2m`
--   descend to SO(3); for all `m ≥ 1`, `4 c_{2m} ≥ 8` (i.e. `c_{2m} ≥ 2`), with
--   equality if and only if `m = 1` (`n = 2`, adjoint representation `j = 1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.so3_gap_two_unique` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L384-L406

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.so3_gap_two_unique (m : Nat) (hm : 1 ≤ m) :
    8 ≤ su2Casimir4 (2 * m) ∧ (su2Casimir4 (2 * m) = 8 ↔ m = 1) := by sorry
