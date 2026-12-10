-- Prove2me | Theorems.hex_b4.hex_3c.Thm_BinaryTrinomials_T12_strict_composite_seven_family
-- name    : BinaryTrinomials.T12_strict_composite_seven_family
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:11:43.049361+00:00
-- url     : https://prove2.me/theorems/b43c31f4-7eee-5d00-88ba-90dabe5c0c0a
-- title:
--   T12 strict composite seven family (ARR-2026-19HWH5MKYH8PBBTY)
-- statement:
--   Formalized theorem `BinaryTrinomials.T12_strict_composite_seven_family` from **Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials** (`ARR-2026-19HWH5MKYH8PBBTY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L187-L194

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.T12_strict_composite_seven_family (t : Nat) (ht : 1 ≤ t) :
    7 < M_mod (3 * t + 1) ∧ M_mod (3 * t + 1) % 7 = 0 := by sorry
