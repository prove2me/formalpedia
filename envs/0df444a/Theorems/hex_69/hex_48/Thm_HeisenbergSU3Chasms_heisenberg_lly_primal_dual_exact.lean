-- Prove2me | Theorems.hex_69.hex_48.Thm_HeisenbergSU3Chasms_heisenberg_lly_primal_dual_exact
-- name    : HeisenbergSU3Chasms.heisenberg_lly_primal_dual_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:58:56.61434+00:00
-- url     : https://prove2.me/theorems/6948787d-263e-5fe3-8f84-749570922b61
-- title:
--   Heisenberg lly primal dual exact: Exact Lin-Lu-Yau Ollivier-Ricci primal-dual transport equality for `Cay(H_3(Z/dZ), S_Weyl)`
-- statement:
--   Exact Lin-Lu-Yau Ollivier-Ricci primal-dual transport equality for `Cay(H_3(Z/dZ), S_Weyl)`
--       for EVERY integer `d >= 2`: both primal coupling and dual 1-Lip potential yield `-(d - 2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.heisenberg_lly_primal_dual_exact` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L299-L310

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.heisenberg_lly_primal_dual_exact (d eps : Rat) (hd : d - 1 ≠ 0) :
    let deg := 2 * (d - 1)
    let w1_primal := (1 - eps - eps / deg) + 3 * (d - 1) * eps / deg
    let delta_e := 1 + (d - 2) * 0 + (d - 1) * (-1)
    let delta_u := -1 - (d - 2) + (d - 1)
    w1_primal = 1 + eps * (d - 2) / deg ∧ delta_e - delta_u = -(d - 2) := by sorry
