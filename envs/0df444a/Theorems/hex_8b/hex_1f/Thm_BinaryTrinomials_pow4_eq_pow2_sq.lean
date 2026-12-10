-- Prove2me | Theorems.hex_8b.hex_1f.Thm_BinaryTrinomials_pow4_eq_pow2_sq
-- name    : BinaryTrinomials.pow4_eq_pow2_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:08:43.728148+00:00
-- url     : https://prove2.me/theorems/8b1f981e-986f-5274-80bc-f080e62ac152
-- title:
--   Pow4 eq pow2 sq: T08: Exact identity M_k = (2^k)^2 + 3 * 1^2 (unique Eisenstein norm form blocking cubic residuacity of 2)
-- statement:
--   T08: Exact identity M_k = (2^k)^2 + 3 * 1^2 (unique Eisenstein norm form blocking cubic residuacity of 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BinaryTrinomials.pow4_eq_pow2_sq` from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L108-L117

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.pow4_eq_pow2_sq (k : Nat) : pow4 k = npow 2 k * npow 2 k := by sorry
