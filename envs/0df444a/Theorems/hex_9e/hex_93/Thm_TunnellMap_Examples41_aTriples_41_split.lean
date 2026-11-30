-- Prove2me | Theorems.hex_9e.hex_93.Thm_TunnellMap_Examples41_aTriples_41_split
-- name    : TunnellMap.Examples41.aTriples_41_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:19:54.357135+00:00
-- url     : https://prove2.me/theorems/9e93cbaa-d8e7-5c6e-8957-bc5bfd74fe68
-- title:
--   Examples41: a Triples 41 split
-- statement:
--   The two parts exhaust the target enumeration.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L98-L102
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L98-L102

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.aTriples_41_split :
    (aDirectTriples 41).length + (aResidualTriples 41).length =
      Fintype.card (ARep 41) := by sorry
