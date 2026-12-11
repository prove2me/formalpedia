-- Prove2me | Theorems.hex_b5.hex_2f.Thm_HeisenbergDavenport_s2Word_length
-- name    : HeisenbergDavenport.s2Word_length
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:01:39.723252+00:00
-- url     : https://prove2.me/theorems/b52f7e69-b98d-5ab8-afcc-552cfaa4eff6
-- title:
--   S2 Word length (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.s2Word_length` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L425-L429

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.s2Word_length (k : Nat) (hk : 1 ≤ k) :
    (s2Word k).length = 3 * (2 * k + 1) - 1 := by sorry
