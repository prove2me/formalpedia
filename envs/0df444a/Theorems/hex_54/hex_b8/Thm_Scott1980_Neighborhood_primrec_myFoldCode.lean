-- Prove2me | Theorems.hex_54.hex_b8.Thm_Scott1980_Neighborhood_primrec_myFoldCode
-- name    : Scott1980.Neighborhood.primrec_myFoldCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:18:46.767728+00:00
-- url     : https://prove2.me/theorems/54b807a5-4191-5118-97cf-9b4104923ef8
-- title:
--   Neighborhood: primrec my Fold Code
-- statement:
--   **`myFoldCode` is primitive recursive** (Part 2's headline `Nat.Primrec` claim).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L178-L182
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L178-L182

import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
variable (P qChar cons)

theorem Scott1980.Neighborhood.primrec_myFoldCode (hqCharp : Nat.Primrec qChar) (hconsp : Nat.Primrec cons) :
    Nat.Primrec (myFoldCode P qChar cons) := by sorry
