-- Prove2me | Theorems.hex_6e.hex_11.Thm_BinaryTrinomials_pow4_mod19_period9
-- name    : BinaryTrinomials.pow4_mod19_period9
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:11:25.662906+00:00
-- url     : https://prove2.me/theorems/6e110a69-8f1d-5015-9eda-156174ebec48
-- title:
--   Pow4 mod19 period9: T11: Infinite modular obstruction (prime 19): 19 | M_{9t+2} for every t >= 0
-- statement:
--   T11: Infinite modular obstruction (prime 19): 19 | M_{9t+2} for every t >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BinaryTrinomials.pow4_mod19_period9` from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L163-L167

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.pow4_mod19_period9 (k : Nat) : pow4 (k + 9) % 19 = pow4 k % 19 := by sorry
