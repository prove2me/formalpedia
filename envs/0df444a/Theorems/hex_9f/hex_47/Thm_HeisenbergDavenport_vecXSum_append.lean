-- Prove2me | Theorems.hex_9f.hex_47.Thm_HeisenbergDavenport_vecXSum_append
-- name    : HeisenbergDavenport.vecXSum_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:00:56.397639+00:00
-- url     : https://prove2.me/theorems/9f47b486-3631-5154-8cc6-16ec33520c90
-- title:
--   Vec XSum append (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.vecXSum_append` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L195-L199

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.vecXSum_append (l1 l2 : List HElem) :
    vecXSum (l1 ++ l2) = vecXSum l1 + vecXSum l2 := by sorry
