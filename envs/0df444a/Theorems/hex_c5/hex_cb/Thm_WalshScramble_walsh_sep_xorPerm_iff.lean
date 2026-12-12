-- Prove2me | Theorems.hex_c5.hex_cb.Thm_WalshScramble_walsh_sep_xorPerm_iff
-- name    : WalshScramble.walsh_sep_xorPerm_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:33:48.943643+00:00
-- url     : https://prove2.me/theorems/c5cbc562-8c1f-5905-92fa-00b1268c3264
-- title:
--   Walsh sep xor Perm iff: Exact invariance of `S_k` under every XOR automorphism `Π_τ`
-- statement:
--   Exact invariance of `S_k` under every XOR automorphism `Π_τ`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WalshScramble.walsh_sep_xorPerm_iff` from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L597-L608

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.walsh_sep_xorPerm_iff (k τ : Nat) (hτ : τ < 2 ^ k) (x : Nat → Bool) :
    inWalshSep k (xorPerm τ x) ↔ inWalshSep k x := by sorry
