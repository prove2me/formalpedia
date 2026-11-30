-- Prove2me | Theorems.hex_51.hex_ae.Thm_Scott1980_Neighborhood_Theorem614_gcomp_rho_zero_rel
-- name    : Scott1980.Neighborhood.Theorem614.gcomp_rho_zero_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:35:01.714906+00:00
-- url     : https://prove2.me/theorems/51ae0797-fcd3-59c2-988e-bac015b02a17
-- title:
--   Theorem614: gcomp rho zero rel
-- statement:
--   For a strict homomorphism `g`, the base `g ∘ ρ₀` is the least map: it relates `X` only to the
--   master of `E`, independent of `g`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L492-L503
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L492-L503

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

theorem Scott1980.Neighborhood.Theorem614.gcomp_rho_zero_rel (s : Setup.{w}) (hΓ : ∀ X, s.Γ.mem X → X = s.Γ.master)
    (B : TAlgebra s.T) {g : ApproximableMap (colim s) B.carrier.sys} (hg : IsStrict g)
    {X : Set s.Tok} {Z : Set B.carrier.carrier} :
    (g.comp (rho s 0)).rel X Z ↔ (colim s).mem X ∧ Z = B.carrier.sys.master := by sorry
