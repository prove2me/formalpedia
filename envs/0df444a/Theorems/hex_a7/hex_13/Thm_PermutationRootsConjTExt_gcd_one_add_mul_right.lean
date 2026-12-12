-- Prove2me | Theorems.hex_a7.hex_13.Thm_PermutationRootsConjTExt_gcd_one_add_mul_right
-- name    : PermutationRootsConjTExt.gcd_one_add_mul_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:11:28.816745+00:00
-- url     : https://prove2.me/theorems/a71352ea-af9e-5fd2-88e7-25df76319657
-- title:
--   Gcd one add mul right: Theorem 7: Binomial-numerator unit property gcd(1 + i * q, q) = 1
-- statement:
--   Theorem 7: Binomial-numerator unit property gcd(1 + i * q, q) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutationRootsConjTExt.gcd_one_add_mul_right` from `lean/PermutationRootsConjTExt.lean` (`ARR-2026-2P7XZS5ZK68S4RP1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Unconditional Resolution of Rivera Conjecture 1.4, General-Remainder Artin-Hasse p-adic Valuation Laws, Sharp Parity Splits, Complete {2,3,5,7}-Smooth ", AIRR.SCIENCE record ARR-2026-2P7XZS5ZK68S4RP1, https://airr.science/papers/ARR-2026-2P7XZS5ZK68S4RP1/ — lean/PermutationRootsConjTExt.lean#L122-L129

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem PermutationRootsConjTExt.gcd_one_add_mul_right (i q : Nat) : Nat.gcd (1 + i * q) q = 1 := by sorry
