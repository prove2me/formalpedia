-- Prove2me | Theorems.hex_78.hex_bd.Thm_Octonion_tbl_4_5
-- name    : Octonion.tbl_4_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:25:59.810614+00:00
-- url     : https://prove2.me/theorems/78bdcfed-f8b6-4e48-9178-32d869a0a580
-- title:
--   Octonion: tbl 4 5
-- statement:
--   The Octonion construction uses the tbl 4 5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionNucleus.lean#L44-L45
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionNucleus.lean#L44-L45

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_dc.hex_6a.Def_CompositionAlgebras_OctonionNucleus
set_option autoImplicit true
set_option maxHeartbeats 4000000
open Octonion

theorem Octonion.tbl_4_5 : mul (basisVec 4) (basisVec 5) = basisVec 7 := by sorry
