-- Prove2me | Theorems.hex_58.hex_7a.Thm_OV82_ballot_diff_identity
-- name    : OV82.ballot_diff_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:38:48.692897+00:00
-- url     : https://prove2.me/theorems/587a381e-e47f-5c69-8769-4743398c9b2c
-- title:
--   Ballot diff identity: Exact Ballot-Difference Identity for odd `n = 2m + 1` (Theorem 4.1(b)):
-- statement:
--   Exact Ballot-Difference Identity for odd `n = 2m + 1` (Theorem 4.1(b)):
--   For every `m ≥ 0` and `1 ≤ k ≤ m`,
--   `(2m + 1 - 2k) * C(2m + 1, k) + (2m + 1) * C(2m, k - 1) = (2m + 1) * C(2m, k)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.ballot_diff_identity` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1026-L1052

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.ballot_diff_identity (m k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ m) :
    (2 * m + 1 - 2 * k) * binom (2 * m + 1) k + (2 * m + 1) * binom (2 * m) (k - 1) =
      (2 * m + 1) * binom (2 * m) k := by sorry
