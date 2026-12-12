-- Prove2me | Theorems.hex_aa.hex_62.Thm_WalshScramble_trinomial_slice_sq_bound
-- name    : WalshScramble.trinomial_slice_sq_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:34:18.79739+00:00
-- url     : https://prove2.me/theorems/aa62058f-08a3-536c-bd6c-6ee9fd0f8325
-- title:
--   Trinomial slice sq bound: Theorem 5.1(b), Exact Integer Trinomial Slice Bound:
-- statement:
--   Theorem 5.1(b), Exact Integer Trinomial Slice Bound:
--       For every `s >= 0`, `trinomialSliceNum(s)^2 * 3(s + 1) <= 8 * 4^s`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WalshScramble.trinomial_slice_sq_bound` from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L1032-L1073

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.trinomial_slice_sq_bound (s : Nat) :
    trinomialSliceNum s * trinomialSliceNum s * (3 * (s + 1)) ≤ 8 * 4 ^ s := by sorry
