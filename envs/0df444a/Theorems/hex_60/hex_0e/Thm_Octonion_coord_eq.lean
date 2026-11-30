-- Prove2me | Theorems.hex_60.hex_0e.Thm_Octonion_coord_eq
-- name    : Octonion.coord_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:25:40.904344+00:00
-- url     : https://prove2.me/theorems/600e3bb4-0d38-472a-b9f8-af7db1832fcb
-- title:
--   Octonion: coord eq
-- statement:
--   The Octonion construction uses the coord eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionNucleus.lean#L32-L33
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionNucleus.lean#L32-L33

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_dc.hex_6a.Def_CompositionAlgebras_OctonionNucleus
set_option autoImplicit true
set_option maxHeartbeats 4000000
open Octonion

theorem Octonion.coord_eq {a b : Octonion} (hab : a = b) (k : Fin 8) : a.coords k = b.coords k := by sorry
