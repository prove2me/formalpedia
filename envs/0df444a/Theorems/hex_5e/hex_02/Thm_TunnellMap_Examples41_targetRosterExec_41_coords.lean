-- Prove2me | Theorems.hex_5e.hex_02.Thm_TunnellMap_Examples41_targetRosterExec_41_coords
-- name    : TunnellMap.Examples41.targetRosterExec_41_coords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:24:35.240583+00:00
-- url     : https://prove2.me/theorems/5e0217d3-0b70-5dd5-9c32-7299e4ed60ff
-- title:
--   Examples41: target Roster Exec 41 coords
-- statement:
--   The four target entries in raw coordinates.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L145-L148
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L145-L148

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.targetRosterExec_41_coords :
    (targetRosterExec 41).map (fun t => t.1.1) =
      [⟨-4, -3, 0⟩, ⟨-4, 3, 0⟩, ⟨0, -3, -1⟩, ⟨0, -3, 1⟩] := by sorry
