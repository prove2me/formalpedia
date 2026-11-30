-- Prove2me | Theorems.hex_d4.hex_87.Thm_Scott1980_Neighborhood_primrec_myStepCode
-- name    : Scott1980.Neighborhood.primrec_myStepCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:48.631645+00:00
-- url     : https://prove2.me/theorems/d487b770-e2ab-547c-8185-55bf0a35b688
-- title:
--   Neighborhood: primrec my Step Code
-- statement:
--   The Neighborhood construction uses the primrec my Step Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L158-L175
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L158-L175

import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
variable (P qChar cons)

theorem Scott1980.Neighborhood.primrec_myStepCode (hqCharp : Nat.Primrec qChar) (hconsp : Nat.Primrec cons) :
    Nat.Primrec (myStepCode P qChar cons) := by sorry
