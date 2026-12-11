-- Prove2me | Theorems.hex_ba.hex_82.Thm_HeisenbergDavenport_s2Word_prod_one
-- name    : HeisenbergDavenport.s2Word_prod_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:02:45.144283+00:00
-- url     : https://prove2.me/theorems/ba82f404-af81-55d7-91d1-84c3d67fd511
-- title:
--   S2 Word prod one (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.s2Word_prod_one` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L431-L478

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.s2Word_prod_one (k : Nat) (hk : 1 ≤ k) :
    HEqMod k (hprod k (s2Word k)) hone := by sorry
