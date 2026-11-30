-- Prove2me | Theorems.hex_9e.hex_75.Thm_Scott1980_Neighborhood_IsComputableSplit_posIdx_mem
-- name    : Scott1980.Neighborhood.IsComputableSplit.posIdx_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:17:10.111916+00:00
-- url     : https://prove2.me/theorems/9e759867-1a9e-42dc-b3d6-fa0c1018665e
-- title:
--   Is Computable Split: pos Idx mem
-- statement:
--   The split's first output is a genuine `W`-neighbourhood whenever it is non-empty (immediate
--   from `posIdx_spec` and `Q.mem_X`). Unlike the structure's original (unconditional) design, this is
--   now conditional on `(split …).1 ≠ ∅` — see `posIdx_spec`'s docstring.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L723-L726
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L723-L726

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718
import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Exercise718
open Scott1980.Neighborhood.IsComputableSplit
variable {α γ : Type*} {V : NeighborhoodSystem α} {W : NeighborhoodSystem γ}
  {P : ComputablePresentation V} {Q : ComputablePresentation W}
  {split : Set α → Set γ → Set α → Set γ × Set γ}

theorem Scott1980.Neighborhood.IsComputableSplit.posIdx_mem (h : IsComputableSplit P Q split) (n m k : ℕ)
    (hne : (split (P.X n) (Q.X m) (P.X k)).1 ≠ ∅) :
    W.mem (split (P.X n) (Q.X m) (P.X k)).1 := by sorry
