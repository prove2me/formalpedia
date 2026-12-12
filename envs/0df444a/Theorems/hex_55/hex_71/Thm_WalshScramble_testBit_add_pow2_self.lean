-- Prove2me | Theorems.hex_55.hex_71.Thm_WalshScramble_testBit_add_pow2_self
-- name    : WalshScramble.testBit_add_pow2_self
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:33:01.248025+00:00
-- url     : https://prove2.me/theorems/55716e11-55ea-5752-aa09-9a750115d0b6
-- title:
--   Test Bit add pow2 self (ARR-2026-0F6MXGVEAH9YJ8AT)
-- statement:
--   Formalized theorem `WalshScramble.testBit_add_pow2_self` from **Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers** (`ARR-2026-0F6MXGVEAH9YJ8AT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L460-L466

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.testBit_add_pow2_self (a m : Nat) (ha : a < 2 ^ m) :
    Nat.testBit (2 ^ m + a) m = true := by sorry
