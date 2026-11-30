-- Prove2me | Theorems.hex_a2.hex_96.Thm_Scott1980_Neighborhood_sub_isComputable_of_isEffectivelyGiven
-- name    : Scott1980.Neighborhood.sub_isComputable_of_isEffectivelyGiven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:37:35.077645+00:00
-- url     : https://prove2.me/theorems/a296d729-97d8-584b-9be0-6f41491ab597
-- title:
--   Neighborhood: sub is Computable of is Effectively Given
-- statement:
--   **Theorem 8.6(c) (Scott 1981, PRG-19), in full: "If `E` is effectively given, then `sub` is
--   computable."** Packages `subApprox_isComputable` with the function-space presentation that Theorem
--   7.5 (`funSpace_isEffectivelyGiven`'s construction, `funPresentation`) builds out of any computable
--   presentation of `E`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86c.lean#L185-L200
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86c.lean#L185-L200

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
import Definitions.hex_af.hex_2e.Def_Scott1980_Neighborhood_Theorem86c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Sub8_6
variable {α : Type*} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.sub_isComputable_of_isEffectivelyGiven (h : E.IsEffectivelyGiven) :
    ∃ Pfun : ComputablePresentation (funSpace E E),
      IsComputableMap Pfun Pfun (subApprox (E := E)) := by sorry
