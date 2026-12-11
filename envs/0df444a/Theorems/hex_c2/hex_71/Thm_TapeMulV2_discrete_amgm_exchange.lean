-- Prove2me | Theorems.hex_c2.hex_71.Thm_TapeMulV2_discrete_amgm_exchange
-- name    : TapeMulV2.discrete_amgm_exchange
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:58:26.422139+00:00
-- url     : https://prove2.me/theorems/c271509f-e0e0-56a0-864d-03138d3cc774
-- title:
--   Discrete amgm exchange: Discrete AM-GM exchange lemma: strictly increases product when factors differ by >= 2
-- statement:
--   Discrete AM-GM exchange lemma: strictly increases product when factors differ by >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.discrete_amgm_exchange` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1552-L1559

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.discrete_amgm_exchange (a b : Nat) (h : a + 2 ≤ b) :
    a * b < (a + 1) * (b - 1) := by sorry
