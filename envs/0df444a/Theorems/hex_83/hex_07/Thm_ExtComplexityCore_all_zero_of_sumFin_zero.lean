-- Prove2me | Theorems.hex_83.hex_07.Thm_ExtComplexityCore_all_zero_of_sumFin_zero
-- name    : ExtComplexityCore.all_zero_of_sumFin_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:38:40.701406+00:00
-- url     : https://prove2.me/theorems/83071721-c75f-5fe0-9c8d-162ff281cd15
-- title:
--   All zero of sum Fin zero: Helper: if a nonnegative sum equals 0, every term equals 0
-- statement:
--   Helper: if a nonnegative sum equals 0, every term equals 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtComplexityCore.all_zero_of_sumFin_zero` from `lean/ExtComplexityCore.lean` (`ARR-2026-0WKHQBJJDA8C4VPT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rational and Constructive Lean 4 Certificates for Non-Additivity of Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-0WKHQBJJDA8C4VPT, https://airr.science/papers/ARR-2026-0WKHQBJJDA8C4VPT/ (DOI: 10.5281/zenodo.24651623) â€” lean/ExtComplexityCore.lean#L207-L226

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT

open ExtComplexityCore

theorem ExtComplexityCore.all_zero_of_sumFin_zero {r : Nat} (f : Fin r → Int)
    (hnn : ∀ k, 0 ≤ f k) (hz : sumFin f = 0) : ∀ k : Fin r, f k = 0 := by sorry
