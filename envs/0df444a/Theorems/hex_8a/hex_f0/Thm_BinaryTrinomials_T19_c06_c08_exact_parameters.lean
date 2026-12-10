-- Prove2me | Theorems.hex_8a.hex_f0.Thm_BinaryTrinomials_T19_c06_c08_exact_parameters
-- name    : BinaryTrinomials.T19_c06_c08_exact_parameters
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:09:38.419112+00:00
-- url     : https://prove2.me/theorems/8af044f0-ec45-5ce0-ba3c-a8ddfe92336f
-- title:
--   T19 c06 c08 exact parameters: T19: Exact massive-degree irreducible targets C06-C08 (k=6, 8, 9) modulus & degree check
-- statement:
--   T19: Exact massive-degree irreducible targets C06-C08 (k=6, 8, 9) modulus & degree check.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BinaryTrinomials.T19_c06_c08_exact_parameters` from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L240-L245

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.T19_c06_c08_exact_parameters :
    m_deg 6 = 1366 ∧ M_mod 6 = 4099 ∧
    m_deg 8 = 21846 ∧ M_mod 8 = 65539 ∧
    m_deg 9 = 87382 ∧ M_mod 9 = 262147 := by sorry
