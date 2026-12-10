-- Prove2me | Theorems.hex_8f.hex_97.Thm_BinaryTrinomials_T10_thirteen_divides_M_6t_plus_5
-- name    : BinaryTrinomials.T10_thirteen_divides_M_6t_plus_5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:11:31.860225+00:00
-- url     : https://prove2.me/theorems/8f97ade0-f2f7-5446-bcee-5eadc7a08e8c
-- title:
--   T10 thirteen divides M 6t plus 5 (ARR-2026-19HWH5MKYH8PBBTY)
-- statement:
--   Formalized theorem `BinaryTrinomials.T10_thirteen_divides_M_6t_plus_5` from **Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials** (`ARR-2026-19HWH5MKYH8PBBTY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L153-L161

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.T10_thirteen_divides_M_6t_plus_5 (t : Nat) : M_mod (6 * t + 5) % 13 = 0 := by sorry
