-- Prove2me | Theorems.hex_74.hex_f0.Thm_HeisenbergSU3Chasms_s4_octahedral_cb_exact_root_bounds
-- name    : HeisenbergSU3Chasms.s4_octahedral_cb_exact_root_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:59:55.394995+00:00
-- url     : https://prove2.me/theorems/74f03e68-355b-5957-93ba-7145839207f9
-- title:
--   S4 octahedral cb exact root bounds: Exact rational root isolation for Octahedral `S_4`'s generalized characteristic factor
-- statement:
--   Exact rational root isolation for Octahedral `S_4`'s generalized characteristic factor
--       `f1(x) = 2*x^2 - 9*x + 2 = 0` (`x = (9 - sqrt(65))/4`):
--       certifies `f1(23/100) > 0 > f1(1/4)` together with strict monotonicity/sign exclusions
--       (`f2(x) < 0`, `f3(x) > 0`, `f4'(x) = 6x^2 - 42x + 54 > 0` with `f4(1/4) < 0`) for ALL
--       `x <= 1/4`, rigorously excluding all other factors from `(-infty, 1/4]`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.s4_octahedral_cb_exact_root_bounds` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L564-L585

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.s4_octahedral_cb_exact_root_bounds :
    let f1 : Rat → Rat := fun x => 2 * x * x - 9 * x + 2
    let f2 : Rat → Rat := fun x => 2 * x - 1
    let f3 : Rat → Rat := fun x => 2 * x * x - 17 * x + 18
    let f4 : Rat → Rat := fun x => 2 * x * x * x - 21 * x * x + 54 * x - 32
    0 < f1 (23 / 100) ∧ f1 (1 / 4) < 0 ∧
    (∀ x : Rat, x ≤ 1 / 4 → f2 x < 0 ∧ 0 < f3 x ∧ 0 < 6 * x * x - 42 * x + 54) ∧
    f4 (1 / 4) < 0 ∧
    (23 / 100 : Rat) < 1 / 4 ∧ (1 / 4 : Rat) < 9 / 10 := by sorry
