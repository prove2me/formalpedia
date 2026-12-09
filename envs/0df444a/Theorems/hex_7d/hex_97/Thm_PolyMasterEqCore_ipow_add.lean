-- Prove2me | Theorems.hex_7d.hex_97.Thm_PolyMasterEqCore_ipow_add
-- name    : PolyMasterEqCore.ipow_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:00:59.410085+00:00
-- url     : https://prove2.me/theorems/7d97994c-7d1b-513a-b5a2-af882deb1448
-- title:
--   Ipow add (ARR-2026-52KPQAG60R9SRBQA)
-- statement:
--   Formalized theorem `PolyMasterEqCore.ipow_add` from **Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems** (`ARR-2026-52KPQAG60R9SRBQA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PolyMasterEqCore.lean` (`ARR-2026-52KPQAG60R9SRBQA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Polynomial Master Equations and Critical Solutions in Open Quantum Systems", AIRR.SCIENCE record ARR-2026-52KPQAG60R9SRBQA, https://airr.science/papers/ARR-2026-52KPQAG60R9SRBQA/ (DOI: 10.5281/zenodo.24645675) â€” lean/PolyMasterEqCore.lean#L102-L109

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA

open PolyMasterEqCore

theorem PolyMasterEqCore.ipow_add (r : Int) (a b : Nat) : ipow r (a + b) = ipow r a * ipow r b := by sorry
