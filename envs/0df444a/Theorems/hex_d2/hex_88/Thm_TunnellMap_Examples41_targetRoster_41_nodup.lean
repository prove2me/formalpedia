-- Prove2me | Theorems.hex_d2.hex_88.Thm_TunnellMap_Examples41_targetRoster_41_nodup
-- name    : TunnellMap.Examples41.targetRoster_41_nodup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:29:03.424814+00:00
-- url     : https://prove2.me/theorems/d288139f-18c2-5406-a63a-5f6f38f8c933
-- title:
--   Examples41: target Roster 41 nodup
-- statement:
--   The four target entries are pairwise distinct.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L168-L170
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L168-L170

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.targetRoster_41_nodup : ([t1, t2, t3, t4] : List (AResidual 41)).Nodup := by sorry
