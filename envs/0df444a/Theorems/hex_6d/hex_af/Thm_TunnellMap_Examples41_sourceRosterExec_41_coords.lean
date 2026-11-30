-- Prove2me | Theorems.hex_6d.hex_af.Thm_TunnellMap_Examples41_sourceRosterExec_41_coords
-- name    : TunnellMap.Examples41.sourceRosterExec_41_coords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:22:17.394672+00:00
-- url     : https://prove2.me/theorems/6daf6935-1815-5731-bc98-b610672db7e3
-- title:
--   Examples41: source Roster Exec 41 coords
-- statement:
--   The four roster entries in raw coordinates.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L112-L115
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L112-L115

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.sourceRosterExec_41_coords :
    (sourceRosterExec 41).map (fun s => s.1.1) =
      [⟨-2, -5, -1⟩, ⟨-2, -5, 1⟩, ⟨-2, 5, -1⟩, ⟨-2, 5, 1⟩] := by sorry
