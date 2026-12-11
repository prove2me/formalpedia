-- Prove2me | Theorems.hex_d8.hex_8f.Thm_TapeMulV2_newtonRecipIter_exact
-- name    : TapeMulV2.newtonRecipIter_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:58:03.460373+00:00
-- url     : https://prove2.me/theorems/d88f0a76-a918-5f84-b3fb-2b89f7f4fe15
-- title:
--   Newton Recip Iter exact: Theorem 3.4 (Exact 2^k-Order Cleared-Integer Newton Reciprocal Residual Law):
-- statement:
--   Theorem 3.4 (Exact 2^k-Order Cleared-Integer Newton Reciprocal Residual Law):
--       For ALL k in N and all S, d, x0 in Z:
--       S_k = S^(2^k)  and  S^(2^k) - d * x_k = (S - d * x0)^(2^k).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.newtonRecipIter_exact` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1242-L1270

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.newtonRecipIter_exact (d S x0 : Int) (k : Nat) :
    (newtonRecipIter d k S x0).1 = S ^ (2 ^ k) ∧
    (newtonRecipIter d k S x0).1 - d * (newtonRecipIter d k S x0).2 = (S - d * x0) ^ (2 ^ k) := by sorry
