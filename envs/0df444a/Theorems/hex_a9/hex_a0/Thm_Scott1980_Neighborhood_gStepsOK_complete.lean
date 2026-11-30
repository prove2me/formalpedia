-- Prove2me | Theorems.hex_a9.hex_a0.Thm_Scott1980_Neighborhood_gStepsOK_complete
-- name    : Scott1980.Neighborhood.gStepsOK_complete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:02.445455+00:00
-- url     : https://prove2.me/theorems/a9a04b97-1e57-53cc-b2f1-0a5fc5e3a743
-- title:
--   Neighborhood: g Steps OK complete
-- statement:
--   **Completeness of a chain.** If `(gⁿ).rel (X_a) (X_ℓ)`, then there is a valid `g`-chain from `a`
--   whose final neighbourhood is contained in `X_ℓ`. (The intermediate neighbourhoods are named via
--   `surj`; the relaxed final condition `X_{last} ⊆ X_ℓ` handles the `n = 0` base.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L97-L115
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L97-L115

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.gStepsOK_complete (g : ApproximableMap V V) (P : ComputablePresentation V) :
    ∀ (n a ℓ : ℕ), (g.iterMap n).rel (P.X a) (P.X ℓ) →
      ∃ full, gStepsOK g P a full ∧ P.X (gLastOf a full) ⊆ P.X ℓ := by sorry
