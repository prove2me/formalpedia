-- Prove2me | Theorems.hex_6e.hex_79.Thm_Scott1980_Neighborhood_NeighborhoodSystem_singleton_isComputable
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.singleton_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:47:30.730144+00:00
-- url     : https://prove2.me/theorems/6e79dc9d-63f7-58e6-9670-acb59d12f775
-- title:
--   Neighborhood System: singleton is Computable
-- statement:
--   **Proposition 7.12 — `λ x. {x}` is computable when `D` is effectively given.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L287-L295
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L287-L295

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
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
variable (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.NeighborhoodSystem.singleton_isComputable (cons : ℕ → ℕ) (hconsp : Nat.Primrec cons)
    (hcons : ∀ a b, cons (Nat.pair a b) = 1 ↔ ∃ k, P.X k ⊆ P.X a ∩ P.X b) :
    IsComputableMap P (V.PDPresentation P cons hconsp hcons) ((PDsingletonApproxMap (V := V))) := by sorry
