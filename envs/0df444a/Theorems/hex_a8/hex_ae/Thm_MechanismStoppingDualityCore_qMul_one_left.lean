-- Prove2me | Theorems.hex_a8.hex_ae.Thm_MechanismStoppingDualityCore_qMul_one_left
-- name    : MechanismStoppingDualityCore.qMul_one_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:01:40.672248+00:00
-- url     : https://prove2.me/theorems/a8aecdb1-309c-54c2-8982-2ddf9fe761bd
-- title:
--   Q Mul one left (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.qMul_one_left` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L240-L241

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.qMul_one_left (a : RatQ) : qEq (qMul qOne a) a := by sorry
