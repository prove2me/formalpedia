-- Prove2me | Theorems.hex_d5.hex_67.Thm_WalshScramble_sumInt_xor_perm
-- name    : WalshScramble.sumInt_xor_perm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:33:19.266142+00:00
-- url     : https://prove2.me/theorems/d5678bd3-1036-5320-bd5e-d1f69fe13076
-- title:
--   Sum Int xor perm: Bijection invariance of `sumInt (2^k)` under XOR by any `τ < 2^k`
-- statement:
--   Bijection invariance of `sumInt (2^k)` under XOR by any `τ < 2^k`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WalshScramble.sumInt_xor_perm` from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L468-L574

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.sumInt_xor_perm (k τ : Nat) (hτ : τ < 2 ^ k) (f : Nat → Int) :
    sumInt (2 ^ k) (fun α => f (α ^^^ τ)) = sumInt (2 ^ k) f := by sorry
