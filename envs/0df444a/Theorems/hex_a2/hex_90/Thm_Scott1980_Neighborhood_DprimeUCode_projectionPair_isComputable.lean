-- Prove2me | Theorems.hex_a2.hex_90.Thm_Scott1980_Neighborhood_DprimeUCode_projectionPair_isComputable
-- name    : Scott1980.Neighborhood.DprimeUCode_projectionPair_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:24:16.318182+00:00
-- url     : https://prove2.me/theorems/a290d66a-84fb-4ee7-9281-d3822e4910c9
-- title:
--   Neighborhood: Dprime UCode projection Pair is Computable
-- statement:
--   **Theorem 8.8(b)(vii)(4), full statement.** The projection pair witnessing `D'' ◁ U` (Proposition
--   6.12, applied to `DprimeUCode_subsystem P : DprimeUCode P ◁ U`) is computable in both directions
--   relative to `D''`'s own presentation (`DprimeUCodePresentation`) and `U`'s presentation
--   (`UComputablePresentation`) — the headline claim of Theorem 8.8(b)(vii).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88f.lean#L86-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88f.lean#L86-L91

import Definitions.hex_e0.hex_36.Def_Scott1980_Neighborhood_Theorem88e
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Theorems.hex_81.hex_58.Thm_Domain_Recursive_REPred_proj

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.DprimeUCode_projectionPair_isComputable :
    IsComputableMap (DprimeUCodePresentation P) UComputablePresentation
        (DprimeUCode_subsystem P).inj ∧
      IsComputableMap UComputablePresentation (DprimeUCodePresentation P)
        (DprimeUCode_subsystem P).proj := by sorry
