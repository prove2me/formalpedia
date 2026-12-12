-- Prove2me | Theorems.hex_b0.hex_68.Thm_MechanismStoppingDualityCore_qSub_congr
-- name    : MechanismStoppingDualityCore.qSub_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:02:53.355155+00:00
-- url     : https://prove2.me/theorems/b0686cad-bc1b-533c-a6dd-7cf7d2df7bf0
-- title:
--   Q Sub congr (ARR-2026-0PC61FD2NR86GAEM)
-- statement:
--   Formalized theorem `MechanismStoppingDualityCore.qSub_congr` from **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MechanismStoppingDualityCore.lean` (`ARR-2026-0PC61FD2NR86GAEM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean#L268-L270

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem MechanismStoppingDualityCore.qSub_congr {a a' b b' : RatQ} (ha : qEq a a') (hb : qEq b b') :
    qEq (qSub a b) (qSub a' b') := by sorry
