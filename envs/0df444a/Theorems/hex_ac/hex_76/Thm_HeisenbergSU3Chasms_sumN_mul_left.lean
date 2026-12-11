-- Prove2me | Theorems.hex_ac.hex_76.Thm_HeisenbergSU3Chasms_sumN_mul_left
-- name    : HeisenbergSU3Chasms.sumN_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:57:36.379163+00:00
-- url     : https://prove2.me/theorems/ac76e6bd-de9d-56ec-94ed-90e1bf85f381
-- title:
--   Sum N mul left (ARR-2026-6SJDZXK0NV96MVZ6)
-- statement:
--   Formalized theorem `HeisenbergSU3Chasms.sumN_mul_left` from **Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matrix-Pencil Stabilization of Complete Bakry-Emery Curvature, and Entanglement-Witness Chasms Across the Miller-Blichfeldt-Dickson SU(3) Subgroups** (`ARR-2026-6SJDZXK0NV96MVZ6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L81-L85

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.sumN_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumN n (fun i => c * f i) = c * sumN n f := by sorry
