-- Prove2me | Theorems.hex_50.hex_5d.Thm_MechanismStoppingDualityCore_int_mul_right_cancel
-- name    : MechanismStoppingDualityCore.int_mul_right_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:00:59.617404+00:00
-- url     : https://prove2.me/theorems/505d4f26-c61b-5fd1-a9f9-e10e44a48fde
-- title:
--   Int mul right cancel (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.int_mul_right_cancel` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L116-L120

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.int_mul_right_cancel {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by sorry
