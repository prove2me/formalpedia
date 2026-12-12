-- Prove2me | Theorems.hex_64.hex_fc.Thm_WalshScramble_testBit_eq_mod2
-- name    : WalshScramble.testBit_eq_mod2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:31:14.186111+00:00
-- url     : https://prove2.me/theorems/64fc4a38-9201-5e90-9307-ad4e5fb27c58
-- title:
--   Test Bit eq mod2 (ARR-2026-0F6MXGVEAH9YJ8AT)
-- statement:
--   Formalized theorem `WalshScramble.testBit_eq_mod2` from **Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers** (`ARR-2026-0F6MXGVEAH9YJ8AT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L283-L294

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.testBit_eq_mod2 (n j : Nat) :
    Nat.testBit n j = ((n / 2 ^ j) % 2 == 1) := by sorry
