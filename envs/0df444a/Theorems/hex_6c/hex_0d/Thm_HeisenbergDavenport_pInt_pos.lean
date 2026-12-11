-- Prove2me | Theorems.hex_6c.hex_0d.Thm_HeisenbergDavenport_pInt_pos
-- name    : HeisenbergDavenport.pInt_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:59:13.766966+00:00
-- url     : https://prove2.me/theorems/6c0daa96-265a-5acb-9ae6-4d0ad6a015cc
-- title:
--   P Int pos (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.pInt_pos` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L20-L22

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.pInt_pos (k : Nat) : 0 < pInt k := by sorry
