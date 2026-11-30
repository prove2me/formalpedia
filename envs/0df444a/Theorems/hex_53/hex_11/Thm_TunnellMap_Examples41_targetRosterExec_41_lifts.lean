-- Prove2me | Theorems.hex_53.hex_11.Thm_TunnellMap_Examples41_targetRosterExec_41_lifts
-- name    : TunnellMap.Examples41.targetRosterExec_41_lifts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:25:40.676472+00:00
-- url     : https://prove2.me/theorems/531184b5-acce-5fda-ad23-f3eb8b5e11fb
-- title:
--   Examples41: target Roster Exec 41 lifts
-- statement:
--   The four target entries in the manuscript's lifted coordinates.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L151-L156
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L151-L156

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.targetRosterExec_41_lifts :
    (targetRosterExec 41).map residualTargetLift =
      [⟨-4, -3, 0⟩, ⟨-4, 3, 0⟩, ⟨0, -3, -4⟩, ⟨0, -3, 4⟩] := by sorry
