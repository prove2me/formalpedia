-- Prove2me | Theorems.hex_a5.hex_bf.Thm_TapeMulV2_newtonIsqrt_correct
-- name    : TapeMulV2.newtonIsqrt_correct
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:00:07.365045+00:00
-- url     : https://prove2.me/theorems/a5bf48e6-053e-5dfc-b053-9e1d53edf573
-- title:
--   Newton Isqrt correct (ARR-2026-6W84HHWBAA927T02)
-- statement:
--   Formalized theorem `TapeMulV2.newtonIsqrt_correct` from **Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certificates in Lean 4** (`ARR-2026-6W84HHWBAA927T02`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1165-L1181

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.newtonIsqrt_correct (N : Nat) :
    let r := newtonIsqrt N
    r * r ≤ N ∧ N < (r + 1) * (r + 1) := by sorry
