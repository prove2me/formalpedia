-- Prove2me | Theorems.hex_6e.hex_22.Thm_MechanismStoppingDualityCore_qSumFin_mul_right
-- name    : MechanismStoppingDualityCore.qSumFin_mul_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:03:17.063512+00:00
-- url     : https://prove2.me/theorems/6e222774-8c4b-56cd-a76a-7759625c6db9
-- title:
--   Q Sum Fin mul right (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.qSumFin_mul_right` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L440-L446

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.qSumFin_mul_right (f : Nat → RatQ) (c : RatQ) (n : Nat) :
    qEq (qSumFin (fun k => qMul (f k) c) n) (qMul (qSumFin f n) c) := by sorry
