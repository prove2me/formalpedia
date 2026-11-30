-- Prove2me | Theorems.hex_b3.hex_5a.Thm_Scott1980_Neighborhood_Theorem614_gcomp_rho_zero_indep
-- name    : Scott1980.Neighborhood.Theorem614.gcomp_rho_zero_indep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:35:30.849835+00:00
-- url     : https://prove2.me/theorems/b35a212b-6d23-52fa-960f-d728aff5364f
-- title:
--   Theorem614: gcomp rho zero indep
-- statement:
--   The base case of `g`-independence: any two strict maps agree after `∘ ρ₀`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L506-L512
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L506-L512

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

theorem Scott1980.Neighborhood.Theorem614.gcomp_rho_zero_indep (s : Setup.{w}) (hΓ : ∀ X, s.Γ.mem X → X = s.Γ.master)
    (B : TAlgebra s.T) {g g' : ApproximableMap (colim s) B.carrier.sys}
    (hg : IsStrict g) (hg' : IsStrict g') :
    g.comp (rho s 0) = g'.comp (rho s 0) := by sorry
