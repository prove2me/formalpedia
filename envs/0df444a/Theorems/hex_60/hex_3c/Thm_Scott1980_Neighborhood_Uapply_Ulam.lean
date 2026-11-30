-- Prove2me | Theorems.hex_60.hex_3c.Thm_Scott1980_Neighborhood_Uapply_Ulam
-- name    : Scott1980.Neighborhood.Uapply_Ulam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:16:03.785213+00:00
-- url     : https://prove2.me/theorems/603cb90c-ebf1-53e2-b607-dcdab0022317
-- title:
--   Neighborhood: Uapply Ulam
-- statement:
--   **Faithfulness (`β`-soundness) of the self-hosted encoding.** Applying the self-hosted
--   abstraction of `f` recovers `f` itself: `Uapply (Ulam f) x = f(x)`. The internal `λ`-calculus of
--   `𝒰` literally computes the same thing as the "outside" one it is modelling — this is the actual
--   content of "the pay-off," beyond bare notation. Uses only `jArrow_comp_iArrow : j_→∘i_→ = I` (the
--   retraction half of Definition 8.9's fixed pair) and `evalMap`'s defining equation
--   (`evalMap_apply`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise826.lean#L94-L103
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise826.lean#L94-L103

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Uapply_Ulam (f : ApproximableMap U U) (x : U.Element) :
    Uapply (Ulam f) x = f.toElementMap x := by sorry
