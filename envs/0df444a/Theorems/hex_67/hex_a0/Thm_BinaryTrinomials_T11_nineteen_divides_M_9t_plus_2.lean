-- Prove2me | Theorems.hex_67.hex_a0.Thm_BinaryTrinomials_T11_nineteen_divides_M_9t_plus_2
-- name    : BinaryTrinomials.T11_nineteen_divides_M_9t_plus_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:11:37.94926+00:00
-- url     : https://prove2.me/theorems/67a0b29b-a031-5788-9088-f9e8a1251be8
-- title:
--   T11 nineteen divides M 9t plus 2 (ARR-2026-19HWH5MKYH8PBBTY)
-- statement:
--   Formalized theorem `BinaryTrinomials.T11_nineteen_divides_M_9t_plus_2` from **Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials** (`ARR-2026-19HWH5MKYH8PBBTY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L169-L177

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.T11_nineteen_divides_M_9t_plus_2 (t : Nat) : M_mod (9 * t + 2) % 19 = 0 := by sorry
