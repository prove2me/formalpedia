-- Prove2me | Theorems.hex_b2.hex_74.Thm_WoodallGCD_sumFin_add
-- name    : WoodallGCD.sumFin_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:44:00.915761+00:00
-- url     : https://prove2.me/theorems/b27461c2-fc0f-5194-901f-93ca352c1adc
-- title:
--   Sum Fin add (ARR-2026-0CFZ83B3E087PTWT)
-- statement:
--   Formalized theorem `WoodallGCD.sumFin_add` from **The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture** (`ARR-2026-0CFZ83B3E087PTWT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L192-L196

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by sorry
