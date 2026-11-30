-- Prove2me | Theorems.hex_8f.hex_ca.Thm_Scott1980_Neighborhood_ApproximableMap_f_unique_fixedPoint
-- name    : Scott1980.Neighborhood.ApproximableMap.f_unique_fixedPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:33:03.98196+00:00
-- url     : https://prove2.me/theorems/8fcad269-e929-45f2-9246-57359669df4d
-- title:
--   Approximable Map: f unique fixed Point
-- statement:
--   **Exercise 4.23 (Scott 1981, PRG-19) — Eilenberg.** If `f` is approximable and `aₙ` is an
--   *approximation scheme* — (i) `a₀ = ⊥`, (ii) increasing, (iii) `⊔ₙ aₙ = I` (pointwise `IsLUB`),
--   (iv) `aₙ₊₁ ∘ f = aₙ₊₁ ∘ f ∘ aₙ` — then `f` has a **unique** fixed point.
--
--   The unique fixed point is `fix f` (Theorem 4.1).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise423.lean#L54-L87
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise423.lean#L54-L87

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_d3.hex_91.Def_Scott1980_Neighborhood_Exercise423
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.f_unique_fixedPoint (f : ApproximableMap V V) (a : ℕ → ApproximableMap V V)
    (ha0 : ∀ x, (a 0).toElementMap x = V.bot)
    (hlub : ∀ x, IsLUB {y | ∃ n, y = (a n).toElementMap x} x)
    (hcomm : ∀ n x, (a (n + 1)).toElementMap (f.toElementMap x) =
      (a (n + 1)).toElementMap (f.toElementMap ((a n).toElementMap x))) :
    ∃! x, f.toElementMap x = x := by sorry
