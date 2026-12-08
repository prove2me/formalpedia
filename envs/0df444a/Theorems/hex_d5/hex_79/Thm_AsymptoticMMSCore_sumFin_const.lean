-- Prove2me | Theorems.hex_d5.hex_79.Thm_AsymptoticMMSCore_sumFin_const
-- name    : AsymptoticMMSCore.sumFin_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:45:26.729293+00:00
-- url     : https://prove2.me/theorems/d5790f71-4208-5c7d-8b6b-8d2e860878af
-- title:
--   Sum Fin const (ARR-2026-5V4TDD4KME94RA75)
-- statement:
--   Formalized theorem `AsymptoticMMSCore.sumFin_const` from **Certified Verification of Asymptotic (1-epsilon)-MMS Allocations** (`ARR-2026-5V4TDD4KME94RA75`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/AsymptoticMMSCore.lean` (`ARR-2026-5V4TDD4KME94RA75`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Asymptotic (1-epsilon)-MMS Allocations", AIRR.SCIENCE record ARR-2026-5V4TDD4KME94RA75, https://airr.science/papers/ARR-2026-5V4TDD4KME94RA75/ (DOI: 10.5281/zenodo.24646455) â€” lean/AsymptoticMMSCore.lean#L105-L112

import Definitions.hex_ed.hex_80.Def_AsymptoticMMSCore_94RA75

open AsymptoticMMSCore

theorem AsymptoticMMSCore.sumFin_const (n : Nat) (c : Int) :
    sumFin (fun _ : Fin n => c) = (n : Int) * c := by sorry
