-- Prove2me | Theorems.hex_70.hex_f1.Thm_HeisenbergSU3Chasms_heisenberg_semiprime_charpoly_factor
-- name    : HeisenbergSU3Chasms.heisenberg_semiprime_charpoly_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:58:30.635387+00:00
-- url     : https://prove2.me/theorems/70f18436-5d04-5d64-9241-a9c0050e8187
-- title:
--   Heisenberg semiprime charpoly factor: Exact 3x3 distinct-semiprime `d = p * q` quotient determinant factorization:
-- statement:
--   Exact 3x3 distinct-semiprime `d = p * q` quotient determinant factorization:
--       `lam = (p*q + 2)/2` ALWAYS factors out identically, leaving a quadratic in `lam`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.heisenberg_semiprime_charpoly_factor` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L254-L275

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.heisenberg_semiprime_charpoly_factor (p q lam : Rat) :
    let a := p - 1
    let b := q - 1
    let c0 := (p * q + 2) / 2
    let m00 := c0 - 2 * a * b - lam
    let m01 := -2 * b
    let m02 := -2 * a
    let m10 := -2 * a * b
    let m11 := c0 + a - 2 * b - lam
    let m12 := -a
    let m20 := -2 * a * b
    let m21 := -b
    let m22 := c0 + b - 2 * a - lam
    let det3 := m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) +
                m02 * (m10 * m21 - m11 * m20)
    det3 = -((-2 * lam + p * q + 2) *
             (-4 * lam * lam - 4 * lam * p * q + 4 * lam * p + 4 * lam * q + 8 * lam +
              3 * p * p * q * q + 6 * p * p * q + 6 * p * q * q - 44 * p * q +
              20 * p + 20 * q - 20)) / 8 := by sorry
