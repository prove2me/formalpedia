-- Prove2me | Theorems.hex_ae.hex_f1.Thm_Scott1980_Neighborhood_Counterexample712C_vshape_not_trianglelefteq_powerDomain
-- name    : Scott1980.Neighborhood.Counterexample712C.vshape_not_trianglelefteq_powerDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:07:36.788685+00:00
-- url     : https://prove2.me/theorems/aef1a9ff-a531-464a-ad18-2ca902f30048
-- title:
--   Counterexample712 C: vshape not trianglelefteq power Domain
-- statement:
--   **Proposition 7.12, Part C is FALSE in general.** The flat two-point domain `Vshape` is *not* a
--   subdomain of its own Smyth power domain: `Vshape ⋬ ℙ(Vshape)`. (Contrast Parts A, B, D, which hold
--   for every `𝒟`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L449-L450
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L449-L450

import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Tactic
import Definitions.hex_44.hex_6d.Def_Scott1980_Neighborhood_Proposition712
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂ Domain.Recursive
open Scott1980.Neighborhood.Counterexample712C
open NeighborhoodSystem
variable {γ δ : Type*}

theorem Scott1980.Neighborhood.Counterexample712C.vshape_not_trianglelefteq_powerDomain : ¬ (Vshape ⊴ Vshape.PowerDomain) := by sorry
