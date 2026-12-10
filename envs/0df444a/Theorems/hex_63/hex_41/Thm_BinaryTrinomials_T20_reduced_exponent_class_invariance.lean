-- Prove2me | Theorems.hex_63.hex_41.Thm_BinaryTrinomials_T20_reduced_exponent_class_invariance
-- name    : BinaryTrinomials.T20_reduced_exponent_class_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:09:45.900102+00:00
-- url     : https://prove2.me/theorems/6341a180-c124-5f02-857f-a16be42667e4
-- title:
--   T20 reduced exponent class invariance: T20: Exact reduced exponent-class preservation under power substitution (D*t, R*t) -> (D, R)
-- statement:
--   T20: Exact reduced exponent-class preservation under power substitution (D*t, R*t) -> (D, R).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BinaryTrinomials.T20_reduced_exponent_class_invariance` from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L247-L253

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.T20_reduced_exponent_class_invariance (D R t : Nat) (ht : 0 < t) :
    Nat.gcd (D * t) (R * t) = Nat.gcd D R * t ∧
    (D * t) / (Nat.gcd D R * t) = D / Nat.gcd D R ∧
    (R * t) / (Nat.gcd D R * t) = R / Nat.gcd D R := by sorry
