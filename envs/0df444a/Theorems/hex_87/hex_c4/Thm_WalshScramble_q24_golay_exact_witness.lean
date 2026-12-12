-- Prove2me | Theorems.hex_87.hex_c4.Thm_WalshScramble_q24_golay_exact_witness
-- name    : WalshScramble.q24_golay_exact_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:32:43.837286+00:00
-- url     : https://prove2.me/theorems/87c4d690-e9c6-5000-b402-9072f87376f2
-- title:
--   Q24 golay exact witness: Theorem 4.1(b) Kernel Witness 3: Exact `[24,12,8]` Extended Binary Golay code arithmetic
-- statement:
--   Theorem 4.1(b) Kernel Witness 3: Exact `[24,12,8]` Extended Binary Golay code arithmetic.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WalshScramble.q24_golay_exact_witness` from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L1332-L1340

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.q24_golay_exact_witness :
    let ballSz := binom 24 0 + binom 24 1 + binom 24 2 + binom 24 3
    let ballBd := 21 * binom 24 3
    let cov := 4096 * ballSz
    let sSz := 2 ^ 24 - cov
    ballSz = 2325 ∧ ballBd = 42504 ∧ sSz = 7254016 ∧ sSz * 2048 = 1771 * 2 ^ 23 ∧
    ballBd < sSz ∧ sSz < 2 ^ 23 := by sorry
