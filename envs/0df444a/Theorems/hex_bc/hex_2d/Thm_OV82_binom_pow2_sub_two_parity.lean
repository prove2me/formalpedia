-- Prove2me | Theorems.hex_bc.hex_2d.Thm_OV82_binom_pow2_sub_two_parity
-- name    : OV82.binom_pow2_sub_two_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:39:18.652059+00:00
-- url     : https://prove2.me/theorems/bc2d75dc-3269-5e97-8f06-c2fc94b13703
-- title:
--   Binom pow2 sub two parity: Universal Mod-2 Lucas Congruence for `n = 2^a - 2`:
-- statement:
--   Universal Mod-2 Lucas Congruence for `n = 2^a - 2`:
--   For every `a ≥ 1` and `k ≤ 2^a - 2`, `C(2^a - 2, k) % 2 = 1` if `k` is even and `0` if `k` is odd.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.binom_pow2_sub_two_parity` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1159-L1185

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.binom_pow2_sub_two_parity (a : Nat) (ha : a ≥ 1) :
    ∀ k, k ≤ 2 ^ a - 2 → binom (2 ^ a - 2) k % 2 = if k % 2 == 0 then 1 else 0 := by sorry
