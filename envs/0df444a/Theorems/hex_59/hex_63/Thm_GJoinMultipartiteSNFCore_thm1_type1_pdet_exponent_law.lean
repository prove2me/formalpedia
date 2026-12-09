-- Prove2me | Theorems.hex_59.hex_63.Thm_GJoinMultipartiteSNFCore_thm1_type1_pdet_exponent_law
-- name    : GJoinMultipartiteSNFCore.thm1_type1_pdet_exponent_law
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:56:15.345343+00:00
-- url     : https://prove2.me/theorems/596310e1-4977-5ec4-909a-dc9fb0ca2ff8
-- title:
--   Thm1 type1 pdet exponent law: Theorem 1: Universal Type-I Complete Multipartite Pseudodeterminant Exponent Law
-- statement:
--   Theorem 1: Universal Type-I Complete Multipartite Pseudodeterminant Exponent Law.
--       For s >= 1 parts of size 2 and N >= n + s - 2, the product of the saturated
--       kernel Gram determinant (s * 2^(s - 1)) and the reduced 2-power (2^(N - n + 2 - s))
--       equals s * 2^(N - n + 1), unifying s = 1 and all singular regimes s >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GJoinMultipartiteSNFCore.thm1_type1_pdet_exponent_law` from `src/lean/GJoinMultipartiteSNFCore.lean` (`ARR-2026-2AEP0RFTZD89ARFK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean#L15-L26

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem GJoinMultipartiteSNFCore.thm1_type1_pdet_exponent_law (N n s : Nat) (hs : 1 <= s) (hN : n + s <= N + 2) :
    (s * 2 ^ (s - 1)) * 2 ^ (N + 2 - n - s) = s * 2 ^ (N + 1 - n) := by sorry
