-- Prove2me | Theorems.hex_bd.hex_04.Thm_HeisenbergSU3Chasms_heisenberg_prime_square_charpoly
-- name    : HeisenbergSU3Chasms.heisenberg_prime_square_charpoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:58:18.433204+00:00
-- url     : https://prove2.me/theorems/bd04a859-eaf5-56d7-8e4f-ea33eb02026e
-- title:
--   Heisenberg prime square charpoly: Exact 2x2 prime-square `d = p^2` quotient characteristic polynomial and factored discriminant
-- statement:
--   Exact 2x2 prime-square `d = p^2` quotient characteristic polynomial and factored discriminant.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.heisenberg_prime_square_charpoly` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L244-L252

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.heisenberg_prime_square_charpoly (p lam : Rat) :
    let c0 := (p * p + 2) / 2
    let n1 := p * (p - 1)
    let n2 := p - 1
    let detQ := (c0 - 2 * n1 - lam) * (c0 - lam) - 4 * n1 * n2
    detQ = (lam + (p * p - 2 * p - 2) / 2) * (lam + (p * p - 2 * p - 2) / 2) -
           (p - 1) * (p - 1) * p * (p + 4) := by sorry
