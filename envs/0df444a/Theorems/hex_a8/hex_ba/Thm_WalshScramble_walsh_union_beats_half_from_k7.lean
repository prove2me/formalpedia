-- Prove2me | Theorems.hex_a8.hex_ba.Thm_WalshScramble_walsh_union_beats_half_from_k7
-- name    : WalshScramble.walsh_union_beats_half_from_k7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:34:25.0688+00:00
-- url     : https://prove2.me/theorems/a8ba5198-5b3b-52c3-958a-f5d740c26f2f
-- title:
--   Walsh union beats half from k7: Theorem 3.2(d)-(e): Unconditional Union-Bound Crossover for ALL `k >= 7` (`n = 2^k >= 128`)
-- statement:
--   Theorem 3.2(d)-(e): Unconditional Union-Bound Crossover for ALL `k >= 7` (`n = 2^k >= 128`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WalshScramble.walsh_union_beats_half_from_k7` from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L1099-L1159

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.walsh_union_beats_half_from_k7 (k : Nat) (hk : 7 ≤ k) :
    k * binom (2 ^ k) (2 ^ (k - 1)) < 2 ^ (2 ^ k - 1) := by sorry
