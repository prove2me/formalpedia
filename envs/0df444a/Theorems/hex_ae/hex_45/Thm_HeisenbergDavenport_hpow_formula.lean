-- Prove2me | Theorems.hex_ae.hex_45.Thm_HeisenbergDavenport_hpow_formula
-- name    : HeisenbergDavenport.hpow_formula
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:00:50.536376+00:00
-- url     : https://prove2.me/theorems/ae457da8-8ead-58a2-8457-9147ca327a11
-- title:
--   Hpow formula (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.hpow_formula` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L116-L136

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.hpow_formula (k : Nat) (g : HElem) (n : Nat) :
    hpow k g n = ⟨(n : Int) * g.x, (n : Int) * g.y, (n : Int) * g.a⟩ := by sorry
