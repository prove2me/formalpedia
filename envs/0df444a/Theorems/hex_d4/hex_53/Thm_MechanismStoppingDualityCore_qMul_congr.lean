-- Prove2me | Theorems.hex_d4.hex_53.Thm_MechanismStoppingDualityCore_qMul_congr
-- name    : MechanismStoppingDualityCore.qMul_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:02:35.404197+00:00
-- url     : https://prove2.me/theorems/d45369db-cd20-5dcc-80e8-41ab0659701f
-- title:
--   Q Mul congr (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.qMul_congr` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L272-L274

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.qMul_congr {a a' b b' : RatQ} (ha : qEq a a') (hb : qEq b b') :
    qEq (qMul a b) (qMul a' b') := by sorry
