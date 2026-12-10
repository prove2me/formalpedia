-- Prove2me | Theorems.hex_ce.hex_3f.Thm_BinaryTrinomials_pow4_succ
-- name    : BinaryTrinomials.pow4_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:08:32.907964+00:00
-- url     : https://prove2.me/theorems/ce3fb97f-c541-5a90-ab96-bb3a5f17ec20
-- title:
--   Pow4 succ: Helper: single step of pow4
-- statement:
--   Helper: single step of pow4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BinaryTrinomials.pow4_succ` from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L49-L50

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.pow4_succ (k : Nat) : pow4 (k + 1) = 4 * pow4 k := by sorry
