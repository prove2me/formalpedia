-- Prove2me | Theorems.hex_c3.hex_53.Thm_OV82_sumRange_even_zero
-- name    : OV82.sumRange_even_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:37:14.090315+00:00
-- url     : https://prove2.me/theorems/c353d0ae-f92b-5280-9a74-8ef37ee2b0bc
-- title:
--   Sum Range even zero (ARR-2026-6KF6QNTQSA8GE8WM)
-- statement:
--   Formalized theorem `OV82.sumRange_even_zero` from **Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomial Congruences for the von zur Gathen--Roche Conjecture** (`ARR-2026-6KF6QNTQSA8GE8WM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1187-L1195

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.sumRange_even_zero (f : Nat → Int) (m : Nat)
    (h : ∀ k, k ≤ m → f k % 2 = 0) : sumRange f m % 2 = 0 := by sorry
