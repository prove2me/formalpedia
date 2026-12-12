-- Prove2me | Theorems.hex_9a.hex_a8.Thm_OV82_odd_prime_no_palindromic_deficit3
-- name    : OV82.odd_prime_no_palindromic_deficit3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:39:30.072403+00:00
-- url     : https://prove2.me/theorems/9aa8e476-33c2-5038-9f83-86ffed46653b
-- title:
--   Odd prime no palindromic deficit3: Theorem 4.1(b)(i) (Universal Odd-Prime Palindromic Deficit-3 Obstruction):
-- statement:
--   Theorem 4.1(b)(i) (Universal Odd-Prime Palindromic Deficit-3 Obstruction):
--   For every odd prime `p = 2m + 1` and every `{0, 1}`-valued palindromic half-spectrum `g`,
--   if `ballotSum m g = 0` then `g` is constant (`∀ k ≤ m, g k = 0` or `∀ k ≤ m, g k = 1`).
--   Consequently, no non-constant palindromic function on an odd prime number of variables has `Δ ≥ 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.odd_prime_no_palindromic_deficit3` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1490-L1614

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.odd_prime_no_palindromic_deficit3 (m : Nat) (hp : IsPrime (2 * m + 1))
    (g : Nat → Int) (hbool : ∀ k, k ≤ m → g k = 0 ∨ g k = 1)
    (hbal : ballotSum m g = 0) :
    (∀ k, k ≤ m → g k = 0) ∨ (∀ k, k ≤ m → g k = 1) := by sorry
