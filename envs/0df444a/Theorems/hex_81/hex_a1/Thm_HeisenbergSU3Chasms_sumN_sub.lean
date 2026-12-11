-- Prove2me | Theorems.hex_81.hex_a1.Thm_HeisenbergSU3Chasms_sumN_sub
-- name    : HeisenbergSU3Chasms.sumN_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:57:30.585927+00:00
-- url     : https://prove2.me/theorems/81a11ebd-99e7-56d2-b06d-0f0a35f6fe62
-- title:
--   Sum N sub (ARR-2026-6SJDZXK0NV96MVZ6)
-- statement:
--   Formalized theorem `HeisenbergSU3Chasms.sumN_sub` from **Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matrix-Pencil Stabilization of Complete Bakry-Emery Curvature, and Entanglement-Witness Chasms Across the Miller-Blichfeldt-Dickson SU(3) Subgroups** (`ARR-2026-6SJDZXK0NV96MVZ6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L75-L79

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.sumN_sub (n : Nat) (f g : Nat → Rat) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by sorry
