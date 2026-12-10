-- Prove2me | Theorems.hex_8b.hex_e9.Thm_BinaryTrinomials_T15_four_prime_sieve_density_5_9
-- name    : BinaryTrinomials.T15_four_prime_sieve_density_5_9
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:09:03.908671+00:00
-- url     : https://prove2.me/theorems/8be9e48e-eed3-5be1-91ce-fe01f3d6d1cd
-- title:
--   T15 four prime sieve density 5 9: T15: Exact 10/18 = 5/9 elimination on Z/18Z by {7, 13, 19, 37} (leaving 8/18 = 4/9 surviving)
-- statement:
--   T15: Exact 10/18 = 5/9 elimination on Z/18Z by {7, 13, 19, 37} (leaving 8/18 = 4/9 surviving).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BinaryTrinomials.T15_four_prime_sieve_density_5_9` from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L211-L215

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.T15_four_prime_sieve_density_5_9 :
    (List.filter (fun r => r % 3 == 1 || r % 6 == 5 || r % 9 == 2 || r % 18 == 4)
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]).length = 10 := by sorry
