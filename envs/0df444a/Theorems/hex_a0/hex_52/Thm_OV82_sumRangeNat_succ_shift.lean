-- Prove2me | Theorems.hex_a0.hex_52.Thm_OV82_sumRangeNat_succ_shift
-- name    : OV82.sumRangeNat_succ_shift
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:36:38.702196+00:00
-- url     : https://prove2.me/theorems/a0523042-13fb-597f-a83e-54771400fa82
-- title:
--   Sum Range Nat succ shift (ARR-2026-6KF6QNTQSA8GE8WM)
-- statement:
--   Formalized theorem `OV82.sumRangeNat_succ_shift` from **Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomial Congruences for the von zur Gathen--Roche Conjecture** (`ARR-2026-6KF6QNTQSA8GE8WM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L187-L193

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.sumRangeNat_succ_shift (f : Nat → Nat) (m : Nat) :
    sumRangeNat f (m + 1) = f 0 + sumRangeNat (fun j => f (j + 1)) m := by sorry
