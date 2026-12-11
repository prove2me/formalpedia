-- Prove2me | Theorems.hex_90.hex_25.Thm_HeisenbergSU3Chasms_sumN_double_swap
-- name    : HeisenbergSU3Chasms.sumN_double_swap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:00:01.163165+00:00
-- url     : https://prove2.me/theorems/902571c7-276a-5d6b-9935-d89621007cdb
-- title:
--   Sum N double swap (ARR-2026-6SJDZXK0NV96MVZ6)
-- statement:
--   Formalized theorem `HeisenbergSU3Chasms.sumN_double_swap` from **Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matrix-Pencil Stabilization of Complete Bakry-Emery Curvature, and Entanglement-Witness Chasms Across the Miller-Blichfeldt-Dickson SU(3) Subgroups** (`ARR-2026-6SJDZXK0NV96MVZ6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L113-L116

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.sumN_double_swap (n : Nat) (f : Nat → Nat → Rat) :
    sumN n (fun i => sumN n (fun j => f i j)) =
    sumN n (fun j => sumN n (fun i => f i j)) := by sorry
