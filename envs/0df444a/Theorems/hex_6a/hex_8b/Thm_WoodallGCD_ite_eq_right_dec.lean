-- Prove2me | Theorems.hex_6a.hex_8b.Thm_WoodallGCD_ite_eq_right_dec
-- name    : WoodallGCD.ite_eq_right_dec
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:44:41.536498+00:00
-- url     : https://prove2.me/theorems/6a8bbc81-3c60-50df-b0bc-88b8afa71bec
-- title:
--   Ite eq right dec (ARR-2026-0CFZ83B3E087PTWT)
-- statement:
--   Formalized theorem `WoodallGCD.ite_eq_right_dec` from **The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture** (`ARR-2026-0CFZ83B3E087PTWT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L495-L499

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.ite_eq_right_dec {α : Type} {p : Prop} [h : Decidable p] {a b : α} (hn : ¬p) :
    (if p then a else b) = b := by sorry
