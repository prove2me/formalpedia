-- Prove2me | Theorems.hex_6e.hex_d7.Thm_TunnellMap_Examples41_bDirectTriples_41
-- name    : TunnellMap.Examples41.bDirectTriples_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:29:25.249803+00:00
-- url     : https://prove2.me/theorems/6ed74d3a-cfd7-5937-a786-73c8f2efb4ac
-- title:
--   Examples41: b Direct Triples 41
-- statement:
--   **The direct source subset:** the eight odd-`z` representations that the
--   quarter-turn branch consumes.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L61-L65
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L61-L65

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.bDirectTriples_41 :
    bDirectTriples 41 =
      [⟨-4, -1, -1⟩, ⟨-4, -1, 1⟩, ⟨-4, 1, -1⟩, ⟨-4, 1, 1⟩,
       ⟨4, -1, -1⟩, ⟨4, -1, 1⟩, ⟨4, 1, -1⟩, ⟨4, 1, 1⟩] := by sorry
