-- Prove2me | Theorems.hex_bd.hex_39.Thm_TunnellMap_Examples41_sourceRosterExec_41_lifts
-- name    : TunnellMap.Examples41.sourceRosterExec_41_lifts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:22:52.98318+00:00
-- url     : https://prove2.me/theorems/bd39a81e-67fa-5014-b98b-4ebf6977f6ec
-- title:
--   Examples41: source Roster Exec 41 lifts
-- statement:
--   The four roster entries in the manuscript's lifted coordinates.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L118-L123
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L118-L123

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.sourceRosterExec_41_lifts :
    (sourceRosterExec 41).map residualSourceLift =
      [⟨-2, -5, -2⟩, ⟨-2, -5, 2⟩, ⟨-2, 5, -2⟩, ⟨-2, 5, 2⟩] := by sorry
