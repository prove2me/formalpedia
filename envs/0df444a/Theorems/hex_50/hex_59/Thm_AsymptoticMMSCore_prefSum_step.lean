-- Prove2me | Theorems.hex_50.hex_59.Thm_AsymptoticMMSCore_prefSum_step
-- name    : AsymptoticMMSCore.prefSum_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:44:55.303023+00:00
-- url     : https://prove2.me/theorems/505949e1-54d1-5248-a20f-f8e64b26c99b
-- title:
--   Pref Sum step (ARR-2026-5V4TDD4KME94RA75)
-- statement:
--   Formalized theorem `AsymptoticMMSCore.prefSum_step` from **Certified Verification of Asymptotic (1-epsilon)-MMS Allocations** (`ARR-2026-5V4TDD4KME94RA75`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/AsymptoticMMSCore.lean` (`ARR-2026-5V4TDD4KME94RA75`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Asymptotic (1-epsilon)-MMS Allocations", AIRR.SCIENCE record ARR-2026-5V4TDD4KME94RA75, https://airr.science/papers/ARR-2026-5V4TDD4KME94RA75/ (DOI: 10.5281/zenodo.24646455) â€” lean/AsymptoticMMSCore.lean#L21-L26

import Definitions.hex_ed.hex_80.Def_AsymptoticMMSCore_94RA75

open AsymptoticMMSCore

theorem AsymptoticMMSCore.prefSum_step {n : Nat} (a : Fin n → Int) (i : Fin n) :
    prefSum a (i.val + 1) - prefSum a i.val = a i := by sorry
