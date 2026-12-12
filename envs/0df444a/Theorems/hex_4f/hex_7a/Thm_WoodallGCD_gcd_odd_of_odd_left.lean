-- Prove2me | Theorems.hex_4f.hex_7a.Thm_WoodallGCD_gcd_odd_of_odd_left
-- name    : WoodallGCD.gcd_odd_of_odd_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:43:37.74749+00:00
-- url     : https://prove2.me/theorems/4f7a0914-dedd-5257-b20b-05b3d59ef5e9
-- title:
--   Gcd odd of odd left (ARR-2026-0CFZ83B3E087PTWT)
-- statement:
--   Formalized theorem `WoodallGCD.gcd_odd_of_odd_left` from **The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture** (`ARR-2026-0CFZ83B3E087PTWT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L31-L40

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.gcd_odd_of_odd_left {a b : Nat} (ha : a % 2 = 1) :
    Nat.gcd a b % 2 = 1 := by sorry
