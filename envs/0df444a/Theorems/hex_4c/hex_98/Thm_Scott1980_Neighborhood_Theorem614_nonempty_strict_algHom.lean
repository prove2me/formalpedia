-- Prove2me | Theorems.hex_4c.hex_98.Thm_Scott1980_Neighborhood_Theorem614_nonempty_strict_algHom
-- name    : Scott1980.Neighborhood.Theorem614.nonempty_strict_algHom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:22:51.547303+00:00
-- url     : https://prove2.me/theorems/4c98795a-e5ea-52d0-8597-3971b00ebbb9
-- title:
--   Theorem614: nonempty strict alg Hom
-- statement:
--   **Existence (Theorem 6.9 applied to `𝒟 ≅ T(𝒟)`).** For any `T`-algebra `B` with a strict
--   structure map, there is a *strict* homomorphism `𝒟 → B`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L301-L303
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L301-L303

import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_66.hex_a0.Def_Scott1980_Neighborhood_Theorem614
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe w
open Scott1980.Neighborhood.Theorem614
variable {α : Type w}

theorem Scott1980.Neighborhood.Theorem614.nonempty_strict_algHom (s : Setup.{w}) (B : TAlgebra s.T) (hk : IsStrict B.str) :
    Nonempty {g : AlgHom (colimAlg s) B // IsStrict g.hom} := by sorry
