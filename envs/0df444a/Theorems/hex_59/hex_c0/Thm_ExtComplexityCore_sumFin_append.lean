-- Prove2me | Theorems.hex_59.hex_c0.Thm_ExtComplexityCore_sumFin_append
-- name    : ExtComplexityCore.sumFin_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:38:08.50727+00:00
-- url     : https://prove2.me/theorems/59c0e644-88ab-5e11-81ec-8769f13b261c
-- title:
--   Sum Fin append: Helper: splitting sumFin over Fin (r1 + r2) into sumFin over Fin r1 + sumFin over Fin r2
-- statement:
--   Helper: splitting sumFin over Fin (r1 + r2) into sumFin over Fin r1 + sumFin over Fin r2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtComplexityCore.sumFin_append` from `lean/ExtComplexityCore.lean` (`ARR-2026-0WKHQBJJDA8C4VPT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rational and Constructive Lean 4 Certificates for Non-Additivity of Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-0WKHQBJJDA8C4VPT, https://airr.science/papers/ARR-2026-0WKHQBJJDA8C4VPT/ (DOI: 10.5281/zenodo.24651623) â€” lean/ExtComplexityCore.lean#L63-L88

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT

open ExtComplexityCore

theorem ExtComplexityCore.sumFin_append {r1 r2 : Nat} (f : Fin (r1 + r2) → Int) :
    sumFin f =
      sumFin (fun k : Fin r1 => f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r1 r2)⟩) +
      sumFin (fun k : Fin r2 => f ⟨r1 + k.val, Nat.add_lt_add_left k.isLt r1⟩) := by sorry
