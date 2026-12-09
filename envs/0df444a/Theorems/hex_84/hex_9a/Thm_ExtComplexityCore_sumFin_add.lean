-- Prove2me | Theorems.hex_84.hex_9a.Thm_ExtComplexityCore_sumFin_add
-- name    : ExtComplexityCore.sumFin_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:37:57.011461+00:00
-- url     : https://prove2.me/theorems/849a860f-259a-58c3-95b3-d066758f2582
-- title:
--   Sum Fin add (ARR-2026-0WKHQBJJDA8C4VPT)
-- statement:
--   Formalized theorem `ExtComplexityCore.sumFin_add` from **Exact Rational and Constructive Lean 4 Certificates for Non-Additivity of Extension Complexity Under Cartesian Products** (`ARR-2026-0WKHQBJJDA8C4VPT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ExtComplexityCore.lean` (`ARR-2026-0WKHQBJJDA8C4VPT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rational and Constructive Lean 4 Certificates for Non-Additivity of Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-0WKHQBJJDA8C4VPT, https://airr.science/papers/ARR-2026-0WKHQBJJDA8C4VPT/ (DOI: 10.5281/zenodo.24651623) â€” lean/ExtComplexityCore.lean#L25-L33

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT

open ExtComplexityCore

theorem ExtComplexityCore.sumFin_add {r : Nat} (f g : Fin r → Int) :
    sumFin (fun k => f k + g k) = sumFin f + sumFin g := by sorry
