-- Prove2me | Theorems.hex_98.hex_8a.Thm_Scott1980_Neighborhood_ApproximableMap_fix_induction
-- name    : Scott1980.Neighborhood.ApproximableMap.fix_induction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:49:45.583446+00:00
-- url     : https://prove2.me/theorems/988a1a8e-ba12-5cad-9c24-211be15a27d8
-- title:
--   Approximable Map: fix induction
-- statement:
--   **Exercise 4.8 (Scott 1981, PRG-19) — fixed-point induction.** If a predicate `P` holds at `⊥`,
--   is preserved by `f`, and is closed under sups of monotone chains, then it holds at `fix(f)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise408.lean#L77-L89
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise408.lean#L77-L89

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_32.hex_0a.Def_Scott1980_Neighborhood_Exercise408
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.fix_induction (f : ApproximableMap V V) (P : V.Element → Prop)
    (hbot : P V.bot)
    (hstep : ∀ x, P x → P (f.toElementMap x))
    (hsup : ∀ (s : ℕ → V.Element) (hmono : Monotone s), (∀ n, P (s n)) → P (supChain s hmono)) :
    P f.fixElement := by sorry
