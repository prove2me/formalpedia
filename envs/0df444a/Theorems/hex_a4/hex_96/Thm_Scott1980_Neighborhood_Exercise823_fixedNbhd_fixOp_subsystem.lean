-- Prove2me | Theorems.hex_a4.hex_96.Thm_Scott1980_Neighborhood_Exercise823_fixedNbhd_fixOp_subsystem
-- name    : Scott1980.Neighborhood.Exercise823.fixedNbhd_fixOp_subsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:27:06.958493+00:00
-- url     : https://prove2.me/theorems/a4968688-9582-4672-bbcf-b1d2b895f206
-- title:
--   Exercise823: fixed Nbhd fix Op subsystem
-- statement:
--   **Exercise 8.23, Claim 2 (initiality with respect to projections).** If `a` is *any* other
--   finitary projection that is a pre-fixed point of the same operator (`tOp t a ≤ a`, in particular
--   any exact alternative solution `tOp t a = a`), then `‖t‖`'s domain embeds as a literal subsystem of
--   `a`'s domain: `D_{‖t‖} ◁ D_a` (hence certainly `D_{‖t‖} ⊴ D_a`, Lemma 6.15) — Scott's "the initial
--   solution... with respect to projections". The proof is Theorem 4.1's minimality
--   (`fixElement_le_of_toElementMap_le`) transported through Exercise 8.16's order-isomorphism
--   `a ≤ b ↔ D_a ◁ D_b`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L290-L309
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L290-L309

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6
open Scott1980.Neighborhood.Exercise823
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise823.fixedNbhd_fixOp_subsystem (t : ApproximableMap (funSpace E E) (funSpace E E))
    (ht : ∀ a, IsFinitaryProjection a → IsFinitaryProjection (tOp t a))
    {a : ApproximableMap E E} (ha : IsFinitaryProjection a) (hpre : tOp t a ≤ a) :
    fixedNbhd (fixOp t) ◁ fixedNbhd a := by sorry
