-- Prove2me | Theorems.hex_cb.hex_26.Thm_WoodallGCD_leadOnes_zero_at
-- name    : WoodallGCD.leadOnes_zero_at
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:47:30.530241+00:00
-- url     : https://prove2.me/theorems/cb265e01-6d77-5c48-9f7b-293f54e2bc0e
-- title:
--   Lead Ones zero at (ARR-2026-0CFZ83B3E087PTWT)
-- statement:
--   Formalized theorem `WoodallGCD.leadOnes_zero_at` from **The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture** (`ARR-2026-0CFZ83B3E087PTWT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L1011-L1031

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.leadOnes_zero_at (n : Nat) (y : Nat → Nat) (hy : ∀ c, c < n → y c = 0 ∨ y c = 1) :
    leadOnes n y < n → y (leadOnes n y) = 0 := by sorry
