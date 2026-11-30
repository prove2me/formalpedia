-- Prove2me | Theorems.hex_92.hex_88.Thm_TunnellMap_Examples41_bResidualTriples_41
-- name    : TunnellMap.Examples41.bResidualTriples_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:16:51.947353+00:00
-- url     : https://prove2.me/theorems/9288332a-3cfc-54da-8fd1-2701ad421542
-- title:
--   Examples41: b Residual Triples 41
-- statement:
--   **The residual source subset:** the eight odd-`z` representations left to
--   the matching, namely `s1, s2, s3, s4` and their four antipodes.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L69-L73
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L69-L73

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.bResidualTriples_41 :
    bResidualTriples 41 =
      [⟨-2, -5, -1⟩, ⟨-2, -5, 1⟩, ⟨-2, 5, -1⟩, ⟨-2, 5, 1⟩,
       ⟨2, -5, -1⟩, ⟨2, -5, 1⟩, ⟨2, 5, -1⟩, ⟨2, 5, 1⟩] := by sorry
