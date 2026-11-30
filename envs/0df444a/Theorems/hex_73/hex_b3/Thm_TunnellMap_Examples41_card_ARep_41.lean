-- Prove2me | Theorems.hex_73.hex_b3.Thm_TunnellMap_Examples41_card_ARep_41
-- name    : TunnellMap.Examples41.card_ARep_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:24:31.671235+00:00
-- url     : https://prove2.me/theorems/73b386df-2c43-5161-a78f-0e2f89425cf7
-- title:
--   Examples41: card ARep 41
-- statement:
--   The 16 representations of `41` by `2x² + y² + 32z²`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L41-L43
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L41-L43

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.card_ARep_41 : Fintype.card (ARep 41) = 16 := by sorry
