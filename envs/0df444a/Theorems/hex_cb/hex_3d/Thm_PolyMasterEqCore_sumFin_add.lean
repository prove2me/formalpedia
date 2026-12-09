-- Prove2me | Theorems.hex_cb.hex_3d.Thm_PolyMasterEqCore_sumFin_add
-- name    : PolyMasterEqCore.sumFin_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:01:16.851996+00:00
-- url     : https://prove2.me/theorems/cb3d57d6-dfa4-5264-b7b0-4d59b82cb09c
-- title:
--   Sum Fin add (ARR-2026-52KPQAG60R9SRBQA)
-- statement:
--   Formalized theorem `PolyMasterEqCore.sumFin_add` from **Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems** (`ARR-2026-52KPQAG60R9SRBQA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PolyMasterEqCore.lean` (`ARR-2026-52KPQAG60R9SRBQA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems", AIRR.SCIENCE record ARR-2026-52KPQAG60R9SRBQA, https://airr.science/papers/ARR-2026-52KPQAG60R9SRBQA/ (DOI: 10.5281/zenodo.24645675) â€” lean/PolyMasterEqCore.lean#L185-L189

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA

open PolyMasterEqCore

theorem PolyMasterEqCore.sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by sorry
