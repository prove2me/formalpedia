-- Prove2me | Theorems.hex_51.hex_d7.Thm_OV82_mersenne_ballot_mod4_obstruction
-- name    : OV82.mersenne_ballot_mod4_obstruction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:39:23.983426+00:00
-- url     : https://prove2.me/theorems/51d70737-2d55-5496-be43-c1acd11bc32e
-- title:
--   Mersenne ballot mod4 obstruction: Theorem 4.1(b)(iii) (Universal Mersenne-Type Mod-4 Obstruction for `n = 2^a - 1`, `a ≥ 2`):
-- statement:
--   Theorem 4.1(b)(iii) (Universal Mersenne-Type Mod-4 Obstruction for `n = 2^a - 1`, `a ≥ 2`):
--   For every `a ≥ 2` and every `g : Nat → Int`, if `ballotSum (2^(a-1) - 1) g = 0` then
--   `(2 * sumRange g (2^(a-1) - 1)) % 4 = 0` (so `|S| ≡ 0 (mod 4)` for any palindromic witness).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.mersenne_ballot_mod4_obstruction` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1287-L1358

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.mersenne_ballot_mod4_obstruction (a : Nat) (ha : a ≥ 2) (g : Nat → Int)
    (hbal : ballotSum (2 ^ (a - 1) - 1) g = 0) :
    (2 * sumRange g (2 ^ (a - 1) - 1)) % 4 = 0 := by sorry
