-- Prove2me | Theorems.hex_a4.hex_01.Thm_OV82_succ_mul_binom_succ
-- name    : OV82.succ_mul_binom_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:38:01.946878+00:00
-- url     : https://prove2.me/theorems/a401842c-83cc-5c4a-a7e3-da44d89dc37e
-- title:
--   Succ mul binom succ: Standard absorption identity `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`
-- statement:
--   Standard absorption identity `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV82.succ_mul_binom_succ` from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L94-L124

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.succ_mul_binom_succ (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by sorry
