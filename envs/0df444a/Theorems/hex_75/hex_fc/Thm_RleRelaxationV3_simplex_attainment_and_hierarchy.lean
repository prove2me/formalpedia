-- Prove2me | Theorems.hex_75.hex_fc.Thm_RleRelaxationV3_simplex_attainment_and_hierarchy
-- name    : RleRelaxationV3.simplex_attainment_and_hierarchy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:53:01.02398+00:00
-- url     : https://prove2.me/theorems/75fc31db-b023-59a2-9eb3-7f6449bbcdb3
-- title:
--   Simplex attainment and hierarchy: Theorem 14 (Simplex Reweighting Attainment & Strict Ordering `2/3 < 73/100 < 25/34 < 3/4`):
-- statement:
--   Theorem 14 (Simplex Reweighting Attainment & Strict Ordering `2/3 < 73/100 < 25/34 < 3/4`):
--       Verifies exact equalization at `p0 = 9/34`, `p_rest = 25/102`, and exact rational gaps.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RleRelaxationV3.simplex_attainment_and_hierarchy` from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L428-L441

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.simplex_attainment_and_hierarchy :
    let p0 : Q := ⟨9, 34, by decide⟩
    let pr : Q := ⟨25, 102, by decide⟩
    let lam : Q := ⟨27, 25, by decide⟩
    qEq (qAdd p0 (qMul (qOfInt 3) pr)) qOne ∧
    qEq (qMul pr lam) p0 ∧
    qEq (qSub qOne p0) ⟨25, 34, by decide⟩ ∧
    qEq (qSub ⟨73, 100, by decide⟩ ⟨2, 3, by decide⟩) ⟨19, 300, by decide⟩ ∧
    qEq (qSub ⟨25, 34, by decide⟩ ⟨73, 100, by decide⟩) ⟨9, 1700, by decide⟩ ∧
    qEq (qSub ⟨25, 34, by decide⟩ ⟨2, 3, by decide⟩) ⟨7, 102, by decide⟩ ∧
    qEq (qSub ⟨3, 4, by decide⟩ ⟨25, 34, by decide⟩) ⟨1, 68, by decide⟩ := by sorry
