-- Prove2me | Theorems.hex_77.hex_ac.Thm_TunnellMap_Examples41_targetRosterExec_41
-- name    : TunnellMap.Examples41.targetRosterExec_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:24:30.404771+00:00
-- url     : https://prove2.me/theorems/77ac682e-c3e5-5704-84b2-0df7f2e1af4f
-- title:
--   Examples41: target Roster Exec 41
-- statement:
--   **The executable residual target roster at `n = 41`.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L141-L142
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L141-L142

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.targetRosterExec_41 : targetRosterExec 41 = [t1, t2, t3, t4] := by sorry
