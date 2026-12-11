-- Prove2me | Theorems.hex_ad.hex_c0.Thm_HeisenbergSU3Chasms_rat_mul_nonneg
-- name    : HeisenbergSU3Chasms.rat_mul_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:56:42.081678+00:00
-- url     : https://prove2.me/theorems/adc014d6-5d79-5d8b-bb1a-77512c86eb31
-- title:
--   Rat mul nonneg
-- statement:
--   ============================================================================ 0. POLYMORPHIC FINITE-SUM & RAT POSITIVITY HELPERS (ZERO MATHLIB) ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.rat_mul_nonneg` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L25-L26

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by sorry
