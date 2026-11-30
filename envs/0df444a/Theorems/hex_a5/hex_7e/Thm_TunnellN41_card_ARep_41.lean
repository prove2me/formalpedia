-- Prove2me | Theorems.hex_a5.hex_7e.Thm_TunnellN41_card_ARep_41
-- name    : TunnellN41.card_ARep_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:55:32.16119+00:00
-- url     : https://prove2.me/theorems/a57e0564-661f-4396-b841-cc2f846a7ba4
-- title:
--   Tunnell N41: card ARep 41
-- statement:
--   **`|A₄₁| = 16`.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L72-L75
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L72-L75

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
import Theorems.hex_73.hex_b3.Thm_TunnellMap_Examples41_card_ARep_41

set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.card_ARep_41 : Nat.card (ARep 41) = 16 := by sorry
