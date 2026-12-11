-- Prove2me | Theorems.hex_d7.hex_54.Thm_HeisenbergSU3Chasms_sumN_double_nonneg
-- name    : HeisenbergSU3Chasms.sumN_double_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:59:02.054061+00:00
-- url     : https://prove2.me/theorems/d7549dc9-00a3-56a3-bf0a-4c1897e6ffad
-- title:
--   Sum N double nonneg (ARR-2026-6SJDZXK0NV96MVZ6)
-- statement:
--   Formalized theorem `HeisenbergSU3Chasms.sumN_double_nonneg` from **Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matrix-Pencil Stabilization of Complete Bakry-Emery Curvature, and Entanglement-Witness Chasms Across the Miller-Blichfeldt-Dickson SU(3) Subgroups** (`ARR-2026-6SJDZXK0NV96MVZ6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L96-L99

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.sumN_double_nonneg (n : Nat) (f : Nat → Nat → Rat)
    (h : ∀ i j, i < n → j < n → 0 ≤ f i j) :
    0 ≤ sumN n (fun i => sumN n (fun j => f i j)) := by sorry
