-- Prove2me | Theorems.hex_a6.hex_34.Thm_HeisenbergSU3Chasms_sumN_succ_front
-- name    : HeisenbergSU3Chasms.sumN_succ_front
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:57:53.300584+00:00
-- url     : https://prove2.me/theorems/a6348362-1349-563e-8f45-eb060beeb9d9
-- title:
--   Sum N succ front: Shifting `sumN (k + 1) f` to pull out the first term `f 0`
-- statement:
--   Shifting `sumN (k + 1) f` to pull out the first term `f 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.sumN_succ_front` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L118-L127

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.sumN_succ_front (k : Nat) (f : Nat → Rat) :
    sumN (k + 1) f = f 0 + sumN k (fun i => f (i + 1)) := by sorry
