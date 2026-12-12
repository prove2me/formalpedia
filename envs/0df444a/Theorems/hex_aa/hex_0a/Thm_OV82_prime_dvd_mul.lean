-- Prove2me | Theorems.hex_aa.hex_0a.Thm_OV82_prime_dvd_mul
-- name    : OV82.prime_dvd_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:37:25.542609+00:00
-- url     : https://prove2.me/theorems/aa0a4cf4-adc7-562e-b3be-259c2f0e0e88
-- title:
--   Prime dvd mul (ARR-2026-6KF6QNTQSA8GE8WM)
-- statement:
--   Formalized theorem `OV82.prime_dvd_mul` from **Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomial Congruences for the von zur Gathen--Roche Conjecture** (`ARR-2026-6KF6QNTQSA8GE8WM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV82_VonZurGathenRoche.lean` (`ARR-2026-6KF6QNTQSA8GE8WM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Centered-Moment Parity Decoupling, Vandermonde Minimal-Support Rigidity, Adjacent-Pair 4-Weight Palindromic Deficit-3 Classification, and Mod-p and Mod-2 Binomi", AIRR.SCIENCE record ARR-2026-6KF6QNTQSA8GE8WM, https://airr.science/papers/ARR-2026-6KF6QNTQSA8GE8WM/ — lean/OV82_VonZurGathenRoche.lean#L1364-L1380

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem OV82.prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by sorry
