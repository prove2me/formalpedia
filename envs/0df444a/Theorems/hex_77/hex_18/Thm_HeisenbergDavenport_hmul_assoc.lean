-- Prove2me | Theorems.hex_77.hex_18.Thm_HeisenbergDavenport_hmul_assoc
-- name    : HeisenbergDavenport.hmul_assoc
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:00:29.169603+00:00
-- url     : https://prove2.me/theorems/77180f08-0c1c-5d0c-93fb-de1d14ae3fbe
-- title:
--   Hmul assoc (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.hmul_assoc` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L96-L100

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.hmul_assoc (k : Nat) (u v w : HElem) :
    hmul k (hmul k u v) w = hmul k u (hmul k v w) := by sorry
