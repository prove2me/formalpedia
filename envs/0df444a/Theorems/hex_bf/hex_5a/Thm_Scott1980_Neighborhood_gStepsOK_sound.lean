-- Prove2me | Theorems.hex_bf.hex_5a.Thm_Scott1980_Neighborhood_gStepsOK_sound
-- name    : Scott1980.Neighborhood.gStepsOK_sound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:06.616934+00:00
-- url     : https://prove2.me/theorems/bf5ad7aa-ce71-5597-b78e-e2209007c66f
-- title:
--   Neighborhood: g Steps OK sound
-- statement:
--   **Soundness of a chain.** A valid `g`-chain from `a` realises the iterate relation
--   `(gᵏ).rel (X_a) (X_{last})` with `k` the chain length.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L75-L92
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L75-L92

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.gStepsOK_sound (g : ApproximableMap V V) (P : ComputablePresentation V) :
    ∀ (full : List ℕ) (a : ℕ), gStepsOK g P a full →
      (g.iterMap full.length).rel (P.X a) (P.X (gLastOf a full)) := by sorry
