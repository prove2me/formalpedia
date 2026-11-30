-- Prove2me | Theorems.hex_5d.hex_d6.Thm_P2M_Scott1980_Neighborhood_inj__injective_88c883a3008e
-- name    : P2M_Scott1980_Neighborhood_inj__injective_88c883a3008e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:47:03.526378+00:00
-- url     : https://prove2.me/theorems/5dd6869b-e205-5774-9136-cfe6d8cb4058
-- title:
--   P2 M Scott1980 Neighborhood inj  injective 88c883a3008e: P2 M Scott1980 Neighborhood inj  injective 88c883a3008e
-- statement:
--   The P2 M Scott1980 Neighborhood inj  injective 88c883a3008e construction uses the P2 M Scott1980 Neighborhood inj  injective 88c883a3008e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise318.lean#L121-L122
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise318.lean#L121-L122

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Definitions.hex_e4.hex_4d.Def_Scott1980_Neighborhood_Exercise318
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*}

theorem P2M_Scott1980_Neighborhood_inj__injective_88c883a3008e {Y Y' : Set β} (h : (inj₁ Y : Set (Option (α ⊕ β))) = inj₁ Y') : Y = Y' := by sorry

alias «Scott1980».«Neighborhood».«inj₁_injective» := P2M_Scott1980_Neighborhood_inj__injective_88c883a3008e
