-- Prove2me | Theorems.hex_5e.hex_9b.Thm_MechanismStoppingDualityCore_qSumFin_congr
-- name    : MechanismStoppingDualityCore.qSumFin_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:02:59.279269+00:00
-- url     : https://prove2.me/theorems/5e9bcc42-a5d2-55ad-8939-2d88475496dc
-- title:
--   Q Sum Fin congr (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.qSumFin_congr` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L404-L410

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.qSumFin_congr {f g : Nat → RatQ} (n : Nat)
    (h : ∀ k, k < n → qEq (f k) (g k)) : qEq (qSumFin f n) (qSumFin g n) := by sorry
