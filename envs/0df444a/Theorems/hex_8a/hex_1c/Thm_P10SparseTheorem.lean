-- Prove2me | Theorems.hex_8a.hex_1c.Thm_P10SparseTheorem
-- name    : P10SparseTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T00:14:17.873431+00:00
-- url     : https://prove2.me/theorems/8a1c7dd5-393e-5242-ad89-ac5f78c1fa29
-- title:
--   Small cyclic tables suffice for sparse-difference FBDD equivalence
-- statement:
--   Two read-once branching DAGs on n bits whose algebraic normal forms differ on at most k monomials agree exactly when all their cyclic coefficient tables agree for every positive modulus at most 4(nk²+1). The deterministic test does not require a list of the differing monomials.
-- source:
--   P10, 20261209T224115Z.

import Definitions.hex_84.hex_e4.Def_P10SparseResult

theorem P10SparseTheorem : SparseBDD.PIT := by sorry
