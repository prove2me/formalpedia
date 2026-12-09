-- Prove2me | Theorems.hex_7d.hex_b8.Thm_ExtComplexityCore_sumFin_nonneg
-- name    : ExtComplexityCore.sumFin_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:37:45.368734+00:00
-- url     : https://prove2.me/theorems/7db8a552-43e9-5f48-81f6-277a48978a12
-- title:
--   Sum Fin nonneg (ARR-2026-0WKHQBJJDA8C4VPT)
-- statement:
--   Formalized theorem `ExtComplexityCore.sumFin_nonneg` from **Exact Rational and Constructive Lean 4 Certificates for Non-Additivity of Extension Complexity Under Cartesian Products** (`ARR-2026-0WKHQBJJDA8C4VPT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ExtComplexityCore.lean` (`ARR-2026-0WKHQBJJDA8C4VPT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rational and Constructive Lean 4 Certificates for Non-Additivity of Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-0WKHQBJJDA8C4VPT, https://airr.science/papers/ARR-2026-0WKHQBJJDA8C4VPT/ (DOI: 10.5281/zenodo.24651623) â€” lean/ExtComplexityCore.lean#L16-L23

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT

open ExtComplexityCore

theorem ExtComplexityCore.sumFin_nonneg {r : Nat} (f : Fin r → Int) (h : ∀ k, 0 ≤ f k) : 0 ≤ sumFin f := by sorry
