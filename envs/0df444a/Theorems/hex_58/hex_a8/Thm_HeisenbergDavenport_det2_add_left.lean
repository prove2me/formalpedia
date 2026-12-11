-- Prove2me | Theorems.hex_58.hex_a8.Thm_HeisenbergDavenport_det2_add_left
-- name    : HeisenbergDavenport.det2_add_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:59:53.844012+00:00
-- url     : https://prove2.me/theorems/58a81071-2fa6-5374-a6b0-581c6bc931db
-- title:
--   Det2 add left (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.det2_add_left` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L51-L55

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.det2_add_left (u v w : HElem) :
    det2 ⟨u.x + v.x, u.y + v.y, 0⟩ w = det2 u w + det2 v w := by sorry
