-- Prove2me | Theorems.hex_72.hex_1d.Thm_Scott1980_Neighborhood_Theorem614_gcomp_eq
-- name    : Scott1980.Neighborhood.Theorem614.gcomp_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:40:01.490189+00:00
-- url     : https://prove2.me/theorems/721dc499-4c86-5bf5-a88b-ad1e55b38de1
-- title:
--   Theorem614: gcomp eq
-- statement:
--   **The underlying maps of two strict homomorphisms coincide**: `g = g ∘ I = g ∘ ⋃ₙ ρₙ =
--   ⋃ₙ (g ∘ ρₙ)`, and the latter is `g`-independent.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L566-L588
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L566-L588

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

theorem Scott1980.Neighborhood.Theorem614.gcomp_eq (s : Setup.{w}) (hΓ : ∀ X, s.Γ.mem X → X = s.Γ.master)
    (B : TAlgebra s.T) (g g' : AlgHom (colimAlg s) B)
    (hg : IsStrict g.hom) (hg' : IsStrict g'.hom) :
    g.hom = g'.hom := by sorry
