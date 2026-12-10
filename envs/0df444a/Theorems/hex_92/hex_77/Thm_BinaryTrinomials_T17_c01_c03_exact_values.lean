-- Prove2me | Theorems.hex_92.hex_77.Thm_BinaryTrinomials_T17_c01_c03_exact_values
-- name    : BinaryTrinomials.T17_c01_c03_exact_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:09:20.383001+00:00
-- url     : https://prove2.me/theorems/9277370c-f871-5f15-b7ae-2f7cdb55e437
-- title:
--   T17 c01 c03 exact values: T17: Exact k=1 exception vs k=2,3 primitive-root boundary (C01-C03 arithmetic check)
-- statement:
--   T17: Exact k=1 exception vs k=2,3 primitive-root boundary (C01-C03 arithmetic check).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BinaryTrinomials.T17_c01_c03_exact_values` from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L227-L232

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.T17_c01_c03_exact_values :
    m_deg 1 = 2 ∧ M_mod 1 = 7 ∧ Nat.lcm 3 6 = 6 ∧
    m_deg 2 = 6 ∧ M_mod 2 = 19 ∧
    m_deg 3 = 22 ∧ M_mod 3 = 67 := by sorry
