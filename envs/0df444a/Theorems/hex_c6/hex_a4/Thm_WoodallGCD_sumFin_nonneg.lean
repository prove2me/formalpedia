-- Prove2me | Theorems.hex_c6.hex_a4.Thm_WoodallGCD_sumFin_nonneg
-- name    : WoodallGCD.sumFin_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:44:20.738114+00:00
-- url     : https://prove2.me/theorems/c6a454c7-0616-51ea-9493-492eb7787a46
-- title:
--   Sum Fin nonneg (ARR-2026-0CFZ83B3E087PTWT)
-- statement:
--   Formalized theorem `WoodallGCD.sumFin_nonneg` from **The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture** (`ARR-2026-0CFZ83B3E087PTWT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L206-L214

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.sumFin_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ i, i < n → f i ≥ 0) :
    sumFin n f ≥ 0 := by sorry
