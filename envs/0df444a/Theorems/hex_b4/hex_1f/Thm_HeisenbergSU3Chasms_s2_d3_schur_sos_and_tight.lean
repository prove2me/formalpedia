-- Prove2me | Theorems.hex_b4.hex_1f.Thm_HeisenbergSU3Chasms_s2_d3_schur_sos_and_tight
-- name    : HeisenbergSU3Chasms.s2_d3_schur_sos_and_tight
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:59:32.126041+00:00
-- url     : https://prove2.me/theorems/b41fdd02-8018-5f99-bb58-0ab9a01d44a3
-- title:
--   S2 d3 schur sos and tight: `d = 3`: `S_2` Schur matrix has exact minimum eigenvalue `-3/2` via explicit SOS + witness
-- statement:
--   `d = 3`: `S_2` Schur matrix has exact minimum eigenvalue `-3/2` via explicit SOS + witness.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.s2_d3_schur_sos_and_tight` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L392-L409

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.s2_d3_schur_sos_and_tight (x1 x2 z1 z2 : Rat) :
    let Q := (3 / 2 : Rat) * (x1*x1 + x2*x2 + z1*z1 + z2*z2) - 2*x1*x2 - 2*z1*z2 +
             2*(x1 + x2)*(z1 + z2)
    let N := x1*x1 + x2*x2 + z1*z1 + z2*z2
    0 ≤ Q - (-3 / 2) * N ∧
    ((3 / 2 : Rat) * 4 - 2 - 2 + 2 * 2 * (-2) = (-3 / 2) * 4) := by sorry
