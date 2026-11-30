-- Prove2me | Theorems.hex_b5.hex_47.Thm_Scott1980_Neighborhood_fixChainChar_spec
-- name    : Scott1980.Neighborhood.fixChainChar_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:06.108958+00:00
-- url     : https://prove2.me/theorems/b5478de4-5a3d-5cbb-b8b0-d16a7a41d430
-- title:
--   Neighborhood: fix Chain Char spec
-- statement:
--   Read-off of the `foldCode`: its `.1` is the last index of `decodeList i`, and its `.2 = 1` iff
--   the decoded chain is consistent.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L319-L325
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L319-L325

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.fixChainChar_spec (fincl : ℕ → ℕ) (c i : ℕ) :
    (fixChainChar P fincl c i).unpair.1 = gLastOf P.masterIdx (decodeList i)
  ∧ ((fixChainChar P fincl c i).unpair.2 = 1 ↔ chainDec fincl c P.masterIdx (decodeList i)) := by sorry
