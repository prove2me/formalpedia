-- Prove2me | Theorems.hex_5f.hex_8a.Thm_OV82_sumRangeNat_add
-- name    : OV82.sumRangeNat_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:36:19.330991+00:00
-- url     : https://prove2.me/theorems/5f8a8675-42d5-5b1b-a57a-aa535468d59f
-- title:
--   Sum Range Nat add (ARR-2026-6KF6QNTQSA8GE8WM)
-- statement:
--   Formalized theorem `OV82.sumRangeNat_add` from **Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomial Congruences for the von zur Gathen--Roche Conjecture** (`ARR-2026-6KF6QNTQSA8GE8WM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L174-L180

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.sumRangeNat_add (f g : Nat → Nat) (m : Nat) :
    sumRangeNat (fun j => f j + g j) m = sumRangeNat f m + sumRangeNat g m := by sorry
