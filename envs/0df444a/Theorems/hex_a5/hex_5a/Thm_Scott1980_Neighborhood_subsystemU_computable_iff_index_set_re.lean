-- Prove2me | Theorems.hex_a5.hex_5a.Thm_Scott1980_Neighborhood_subsystemU_computable_iff_index_set_re
-- name    : Scott1980.Neighborhood.subsystemU_computable_iff_index_set_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:06:35.199558+00:00
-- url     : https://prove2.me/theorems/a55acd0e-8250-5b8f-b995-19224bcba424
-- title:
--   Neighborhood: subsystem U computable iff index set re
-- statement:
--   **Subgoal 6a.** `x` is a computable element of `SubD P` iff its "index set relative to `P`" —
--   the set of `P`-indices `i` with `(toSubsystemSys P x).mem (P.X i)` — is recursively enumerable.
--   `→`: reindex along `decodeList` (`mem_nbhdGen_iff`) then along the singleton-list code. `←`:
--   `REPred.forall_mem_decodeList` directly.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L712-L728
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L712-L728

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_42.hex_41.Def_Scott1980_Neighborhood_Exercise815
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α}
variable (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.subsystemU_computable_iff_index_set_re (x : (SubD P).Element) :
    IsComputableElement (SubDPresentation P) x ↔
      REPred (fun i => (toSubsystemSys P x).mem (P.X i)) := by sorry
