-- Prove2me | Theorems.hex_59.hex_3b.Thm_HeisenbergSU3Chasms_sumN_reverse
-- name    : HeisenbergSU3Chasms.sumN_reverse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:59:14.295017+00:00
-- url     : https://prove2.me/theorems/593b18af-5cc3-5723-bd8a-4108dd6e30f4
-- title:
--   Sum N reverse: Reversing the summation order `i |-> m - 1 - i` leaves `sumN m` invariant
-- statement:
--   Reversing the summation order `i |-> m - 1 - i` leaves `sumN m` invariant.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.sumN_reverse` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L129-L143

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.sumN_reverse (m : Nat) (f : Nat → Rat) :
    sumN m (fun i => f (m - 1 - i)) = sumN m f := by sorry
