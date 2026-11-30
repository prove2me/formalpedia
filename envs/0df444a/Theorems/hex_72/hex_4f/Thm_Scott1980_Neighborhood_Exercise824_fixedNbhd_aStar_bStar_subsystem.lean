-- Prove2me | Theorems.hex_72.hex_4f.Thm_Scott1980_Neighborhood_Exercise824_fixedNbhd_aStar_bStar_subsystem
-- name    : Scott1980.Neighborhood.Exercise824.fixedNbhd_aStar_bStar_subsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:27:23.746476+00:00
-- url     : https://prove2.me/theorems/724f4509-b22c-5fe4-a999-fe0f86b66cf3
-- title:
--   Exercise824: fixed Nbhd a Star b Star subsystem
-- statement:
--   **Exercise 8.24, Claim 2 (initiality with respect to projections).** If `a, b` is *any* other
--   pair of finitary projections that is a pre-fixed point of the same pair of operators
--   (`binOp s a b ≤ a`, `binOp t a b ≤ b`, in particular any exact alternative solution), then
--   `(aStar s t, bStar s t)`'s domains embed as literal subsystems of `a`'s and `b`'s domains:
--   `D_{aStar s t} ◁ D_a`, `D_{bStar s t} ◁ D_b` — Scott's "the initial solution... with respect to
--   projections", for both components simultaneously.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L384-L430
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L384-L430

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.fixedNbhd_aStar_bStar_subsystem (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E))
    (hst : ∀ a b, IsFinitaryProjection a → IsFinitaryProjection b →
      IsFinitaryProjection (binOp s a b) ∧ IsFinitaryProjection (binOp t a b))
    {a b : ApproximableMap E E} (ha : IsFinitaryProjection a) (hb : IsFinitaryProjection b)
    (hpreA : binOp s a b ≤ a) (hpreB : binOp t a b ≤ b) :
    fixedNbhd (aStar s t) ◁ fixedNbhd a ∧ fixedNbhd (bStar s t) ◁ fixedNbhd b := by sorry
