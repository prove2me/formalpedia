-- Prove2me | Theorems.hex_d9.hex_2c.Thm_TunnellMap_Examples41_sourceRoster_41_nodup
-- name    : TunnellMap.Examples41.sourceRoster_41_nodup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:24:17.600877+00:00
-- url     : https://prove2.me/theorems/d92caf81-a496-5ae5-b48b-d26f51ca5446
-- title:
--   Examples41: source Roster 41 nodup
-- statement:
--   The four roster entries are pairwise distinct.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L134-L136
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L134-L136

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.sourceRoster_41_nodup : ([s1, s2, s3, s4] : List (BResidual 41)).Nodup := by sorry
