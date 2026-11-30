-- Prove2me | Theorems.hex_99.hex_43.Thm_Scott1980_Neighborhood_exercise_8_18
-- name    : Scott1980.Neighborhood.exercise_8_18
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:02:44.376067+00:00
-- url     : https://prove2.me/theorems/99437260-e851-47dc-b93b-a2ef88630c19
-- title:
--   Neighborhood: exercise 8 18
-- statement:
--   **Exercise 8.18 (Scott 1981, PRG-19), in full: Proposition 8.10, both halves, all three
--   combinators.** If `a, b : 𝒰 → 𝒰` are projections, then so are `a+b`, `a×b`, `a→b`
--   (`isProjection_combinators`); if moreover `a, b` are finitary, then so are `a+b`, `a×b`, `a→b`
--   (`finitaryProjection_combinators`) — and (packaged inside `IsFinitaryProjection`'s `IsFinitary`
--   witness) the fixed-point set of each is isomorphic to the corresponding construct applied to `D_a`,
--   `D_b` (`sumComb_elementIso`/`prodComb_elementIso`/`arrowComb_elementIso` in `Proposition810b.lean`).
--   No case of Proposition 8.10 is left unestablished.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise818.lean#L49-L54
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise818.lean#L49-L54

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_b7.hex_13.Def_Scott1980_Neighborhood_Exercise818
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.exercise_8_18 {a b : ApproximableMap U U} (ha : IsProjection a) (hb : IsProjection b) :
    (IsProjection (sumComb a b) ∧ IsProjection (prodComb a b) ∧ IsProjection (arrowComb a b)) ∧
      (IsFinitaryProjection a → IsFinitaryProjection b →
        IsFinitaryProjection (sumComb a b) ∧ IsFinitaryProjection (prodComb a b) ∧
          IsFinitaryProjection (arrowComb a b)) := by sorry
