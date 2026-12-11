-- Prove2me | Theorems.hex_63.hex_dc.Thm_HeisenbergDavenport_hprod_replicate
-- name    : HeisenbergDavenport.hprod_replicate
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:01:27.645666+00:00
-- url     : https://prove2.me/theorems/63dc38e5-0fac-5fa4-8246-87e3800a3e9e
-- title:
--   Hprod replicate (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.hprod_replicate` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L347-L352

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.hprod_replicate (k : Nat) (g : HElem) (n : Nat) :
    hprod k (List.replicate n g) = hpow k g n := by sorry
