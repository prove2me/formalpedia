-- Prove2me | Theorems.hex_a5.hex_d3.Thm_MechanismStoppingDualityCore_qMul_assoc
-- name    : MechanismStoppingDualityCore.qMul_assoc
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:01:28.7106+00:00
-- url     : https://prove2.me/theorems/a5d3f0d5-b6c9-5dcb-ba5a-e3bdd609cd62
-- title:
--   Q Mul assoc (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.qMul_assoc` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L234-L235

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.qMul_assoc (a b c : RatQ) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by sorry
