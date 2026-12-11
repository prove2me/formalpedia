-- Prove2me | Theorems.hex_88.hex_53.Thm_HeisenbergDavenport_vecYSum_append
-- name    : HeisenbergDavenport.vecYSum_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:01:03.123682+00:00
-- url     : https://prove2.me/theorems/8853055f-8e68-5067-8c7b-319f30835f86
-- title:
--   Vec YSum append (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.vecYSum_append` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L201-L205

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.vecYSum_append (l1 l2 : List HElem) :
    vecYSum (l1 ++ l2) = vecYSum l1 + vecYSum l2 := by sorry
