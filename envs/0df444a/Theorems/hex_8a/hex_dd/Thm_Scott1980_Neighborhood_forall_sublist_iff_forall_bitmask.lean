-- Prove2me | Theorems.hex_8a.hex_dd.Thm_Scott1980_Neighborhood_forall_sublist_iff_forall_bitmask
-- name    : Scott1980.Neighborhood.forall_sublist_iff_forall_bitmask
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:18:21.992128+00:00
-- url     : https://prove2.me/theorems/8addffac-b705-5938-a22b-9ff7be3dfe29
-- title:
--   Neighborhood: forall sublist iff forall bitmask
-- statement:
--   A universal statement over all sublists of `decodeList c` is a *bounded* universal over bitmasks
--   `b < 2 ^ c` (using `(decodeList c).length ≤ c`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L357-L366
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L357-L366

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.forall_sublist_iff_forall_bitmask (c : ℕ) (p : List ℕ → Prop) :
    (∀ sub, sub.Sublist (decodeList c) → p sub) ↔
      ∀ b, b < 2 ^ c → p (bitSelect (decodeList c) b) := by sorry
