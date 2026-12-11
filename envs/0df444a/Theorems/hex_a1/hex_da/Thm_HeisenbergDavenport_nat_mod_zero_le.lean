-- Prove2me | Theorems.hex_a1.hex_da.Thm_HeisenbergDavenport_nat_mod_zero_le
-- name    : HeisenbergDavenport.nat_mod_zero_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:01:45.597521+00:00
-- url     : https://prove2.me/theorems/a1da56d2-49be-5dad-a198-f6af21d651f5
-- title:
--   Nat mod zero le: Helper for `Nat`: if `a ≤ p` and `a % p = 0` with `p ≥ 1`, then `a = 0 ∨ a = p`
-- statement:
--   Helper for `Nat`: if `a ≤ p` and `a % p = 0` with `p ≥ 1`, then `a = 0 ∨ a = p`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergDavenport.nat_mod_zero_le` from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L480-L490

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.nat_mod_zero_le (a p : Nat) (hp : 1 ≤ p) (hle : a ≤ p) (hmod : a % p = 0) :
    a = 0 ∨ a = p := by sorry
