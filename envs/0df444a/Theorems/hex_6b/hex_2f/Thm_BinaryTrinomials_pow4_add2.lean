-- Prove2me | Theorems.hex_6b.hex_2f.Thm_BinaryTrinomials_pow4_add2
-- name    : BinaryTrinomials.pow4_add2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:10:07.083764+00:00
-- url     : https://prove2.me/theorems/6b2f22b0-376c-568e-b313-05af39973b78
-- title:
--   Pow4 add2: Helper: 4^(k+2) = 16 * 4^k
-- statement:
--   Helper: 4^(k+2) = 16 * 4^k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BinaryTrinomials.pow4_add2` from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L52-L55

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.pow4_add2 (k : Nat) : pow4 (k + 2) = 16 * pow4 k := by sorry
