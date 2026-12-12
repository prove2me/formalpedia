-- Prove2me | Theorems.hex_5a.hex_9d.Thm_WalshScramble_xorPerm_involution
-- name    : WalshScramble.xorPerm_involution
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:31:23.050274+00:00
-- url     : https://prove2.me/theorems/5a9de438-69d7-55c7-b5d9-e7fd5b6ebf51
-- title:
--   Xor Perm involution: `Π_τ` is an involution: `Π_τ (Π_τ x) = x`
-- statement:
--   `Π_τ` is an involution: `Π_τ (Π_τ x) = x`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WalshScramble.xorPerm_involution` from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L433-L436

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.xorPerm_involution (τ : Nat) (x : Nat → Bool) (α : Nat) :
    xorPerm τ (xorPerm τ x) α = x α := by sorry
