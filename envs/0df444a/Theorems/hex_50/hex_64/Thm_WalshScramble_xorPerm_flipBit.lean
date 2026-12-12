-- Prove2me | Theorems.hex_50.hex_64.Thm_WalshScramble_xorPerm_flipBit
-- name    : WalshScramble.xorPerm_flipBit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:31:31.072328+00:00
-- url     : https://prove2.me/theorems/5064a390-3df9-51b1-9ca6-d6024d8ecbb6
-- title:
--   Xor Perm flip Bit: `Π_τ` commutes with single-bit flips (hence is a graph automorphism of `Q_{2^k}`)
-- statement:
--   `Π_τ` commutes with single-bit flips (hence is a graph automorphism of `Q_{2^k}`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WalshScramble.xorPerm_flipBit` from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L438-L451

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.xorPerm_flipBit (τ β : Nat) (x : Nat → Bool) (α : Nat) :
    xorPerm τ (flipBit x β) α = flipBit (xorPerm τ x) (β ^^^ τ) α := by sorry
