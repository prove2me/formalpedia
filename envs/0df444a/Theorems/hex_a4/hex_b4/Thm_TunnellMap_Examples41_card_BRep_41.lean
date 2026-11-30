-- Prove2me | Theorems.hex_a4.hex_b4.Thm_TunnellMap_Examples41_card_BRep_41
-- name    : TunnellMap.Examples41.card_BRep_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:23:37.036161+00:00
-- url     : https://prove2.me/theorems/a4b47091-f869-5f52-8642-ae22b61eb8f8
-- title:
--   Examples41: card BRep 41
-- statement:
--   The 32 representations of `41` by `2x² + y² + 8z²`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L36-L38
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L36-L38

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.card_BRep_41 : Fintype.card (BRep 41) = 32 := by sorry
