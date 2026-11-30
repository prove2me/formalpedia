-- Prove2me | Theorems.hex_58.hex_cb.Thm_Scott1980_Neighborhood_ExampleB_sigmaElt_append
-- name    : Scott1980.Neighborhood.ExampleB.sigmaElt_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:49:28.389208+00:00
-- url     : https://prove2.me/theorems/58cb5bd1-9f11-442b-ab2b-bb87d7c6dd51
-- title:
--   Example B: sigma Elt append
-- statement:
--   **`σ` and `τ` prepend in sequence, like concatenation.** `(στ)x = σ(τx)`: applying the
--   prefix `σ ++ τ` in one step agrees with applying `τ` first and then `σ`. (Used in Exercise 2.16's
--   second half — the uniqueness of the parity map — to unfold `f(σ₁σ₂ … σₙx)` one token at a time.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L248-L259
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L248-L259

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.ExampleB.sigmaElt_append (σ τ : Str) (x : B.Element) :
    sigmaElt (σ ++ τ) x = sigmaElt σ (sigmaElt τ x) := by sorry
