-- Prove2me | Theorems.hex_ab.hex_db.Thm_HeisenbergDavenport_areaSum_append
-- name    : HeisenbergDavenport.areaSum_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:02:09.50851+00:00
-- url     : https://prove2.me/theorems/abdb96c2-3eb4-54b7-a89b-e0504703d157
-- title:
--   Area Sum append (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.areaSum_append` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L213-L221

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.areaSum_append (l1 l2 : List HElem) :
    areaSum (l1 ++ l2) =
      areaSum l1 + areaSum l2 + (vecXSum l1 * vecYSum l2 - vecYSum l1 * vecXSum l2) := by sorry
