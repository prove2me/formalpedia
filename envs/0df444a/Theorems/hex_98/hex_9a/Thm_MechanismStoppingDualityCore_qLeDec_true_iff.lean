-- Prove2me | Theorems.hex_98.hex_9a.Thm_MechanismStoppingDualityCore_qLeDec_true_iff
-- name    : MechanismStoppingDualityCore.qLeDec_true_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:00:24.753525+00:00
-- url     : https://prove2.me/theorems/989a833a-f35f-5953-8913-5a69dc578252
-- title:
--   Q Le Dec true iff (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.qLeDec_true_iff` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L100-L101

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.qLeDec_true_iff (a b : RatQ) : qLeDec a b = true ↔ qLe a b := by sorry
