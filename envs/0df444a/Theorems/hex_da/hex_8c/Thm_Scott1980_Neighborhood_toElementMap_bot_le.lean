-- Prove2me | Theorems.hex_da.hex_8c.Thm_Scott1980_Neighborhood_toElementMap_bot_le
-- name    : Scott1980.Neighborhood.toElementMap_bot_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:46:58.148136+00:00
-- url     : https://prove2.me/theorems/da8cbed4-77ea-545a-ad7d-f8fde516cb62
-- title:
--   Neighborhood: to Element Map bot le
-- statement:
--   If `f` sends the master input to only the master output, then `f` sends `⊥` to `⊥`
--   (more precisely, `≤ ⊥`, i.e. `= ⊥` by `bot_le`). The elementwise membership at `⊥` is read off the
--   relation at `V₀.master` via `rel_iff_mem_principal` (`⊥ = ↑Δ`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L142-L147
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L142-L147

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α β γ δ : Type*}

theorem Scott1980.Neighborhood.toElementMap_bot_le {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
    (f : ApproximableMap V₀ V₁) (h : ∀ {Y}, f.rel V₀.master Y → Y = V₁.master) :
    f.toElementMap V₀.bot ≤ V₁.bot := by sorry
