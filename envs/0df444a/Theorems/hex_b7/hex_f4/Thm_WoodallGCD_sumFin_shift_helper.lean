-- Prove2me | Theorems.hex_b7.hex_f4.Thm_WoodallGCD_sumFin_shift_helper
-- name    : WoodallGCD.sumFin_shift_helper
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:44:27.266835+00:00
-- url     : https://prove2.me/theorems/b7f42c8f-bec0-5466-a125-408cbb49bcd4
-- title:
--   Sum Fin shift helper (ARR-2026-0CFZ83B3E087PTWT)
-- statement:
--   Formalized theorem `WoodallGCD.sumFin_shift_helper` from **The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture** (`ARR-2026-0CFZ83B3E087PTWT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L216-L235

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.sumFin_shift_helper (τ : Nat) (hτ : τ ≥ 1) (t : Nat → Int) (k : Nat) (hk : k < τ) :
    sumFin (k + 1) (fun i => t ((i + τ - 1) % τ)) = t (τ - 1) + sumFin k t := by sorry
