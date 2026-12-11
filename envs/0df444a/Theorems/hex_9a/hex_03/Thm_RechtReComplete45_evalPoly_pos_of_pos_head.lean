-- Prove2me | Theorems.hex_9a.hex_03.Thm_RechtReComplete45_evalPoly_pos_of_pos_head
-- name    : RechtReComplete45.evalPoly_pos_of_pos_head
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:56:14.965389+00:00
-- url     : https://prove2.me/theorems/9a0313a1-cf39-562e-9917-951d2c804d2b
-- title:
--   Eval Poly pos of pos head: If constant term > 0 and all higher coefficients >= 0, then P(n_0 + y) > 0 for all y >= 0
-- statement:
--   If constant term > 0 and all higher coefficients >= 0, then P(n_0 + y) > 0 for all y >= 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReComplete45.evalPoly_pos_of_pos_head` from `src/lean/RechtReComplete45.lean` (`ARR-2026-5YG0TT1H3V9EP97Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of the Degree-4 Recht-Re Noncommutative Arithmetic-Geometric Mean Conjecture, Exact Phase Transition n_*(5) = 6, and Globally Sharp Lower Co", AIRR.SCIENCE record ARR-2026-5YG0TT1H3V9EP97Z, https://airr.science/papers/ARR-2026-5YG0TT1H3V9EP97Z/ — src/lean/RechtReComplete45.lean#L308-L314

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem RechtReComplete45.evalPoly_pos_of_pos_head (a : Int) (rest : List Int) (y : Int) (hy : y ≥ 0)
    (ha : a > 0) (hrest : ∀ c ∈ rest, c ≥ 0) : evalPoly (a :: rest) y > 0 := by sorry
