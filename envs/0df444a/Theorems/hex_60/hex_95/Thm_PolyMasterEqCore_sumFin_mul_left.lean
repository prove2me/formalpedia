-- Prove2me | Theorems.hex_60.hex_95.Thm_PolyMasterEqCore_sumFin_mul_left
-- name    : PolyMasterEqCore.sumFin_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:01:22.870494+00:00
-- url     : https://prove2.me/theorems/609503dc-0f9a-55e2-92c3-78e375728fbf
-- title:
--   Sum Fin mul left (ARR-2026-52KPQAG60R9SRBQA)
-- statement:
--   Formalized theorem `PolyMasterEqCore.sumFin_mul_left` from **Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems** (`ARR-2026-52KPQAG60R9SRBQA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PolyMasterEqCore.lean` (`ARR-2026-52KPQAG60R9SRBQA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems", AIRR.SCIENCE record ARR-2026-52KPQAG60R9SRBQA, https://airr.science/papers/ARR-2026-52KPQAG60R9SRBQA/ (DOI: 10.5281/zenodo.24645675) â€” lean/PolyMasterEqCore.lean#L191-L195

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA

open PolyMasterEqCore

theorem PolyMasterEqCore.sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by sorry
