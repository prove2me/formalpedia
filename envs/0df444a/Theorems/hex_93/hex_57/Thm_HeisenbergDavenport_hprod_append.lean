-- Prove2me | Theorems.hex_93.hex_57.Thm_HeisenbergDavenport_hprod_append
-- name    : HeisenbergDavenport.hprod_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:02:27.185069+00:00
-- url     : https://prove2.me/theorems/93573fcc-542f-5fd4-9c12-b5aa73b388a4
-- title:
--   Hprod append (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.hprod_append` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L235-L241

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.hprod_append (k : Nat) (l1 l2 : List HElem) :
    hprod k (l1 ++ l2) = hmul k (hprod k l1) (hprod k l2) := by sorry
