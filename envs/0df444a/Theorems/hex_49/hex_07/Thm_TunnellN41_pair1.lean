-- Prove2me | Theorems.hex_49.hex_07.Thm_TunnellN41_pair1
-- name    : TunnellN41.pair1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:12:34.264157+00:00
-- url     : https://prove2.me/theorems/4907c93c-5a9a-56e6-aea6-7fa941c5275f
-- title:
--   Tunnell N41: pair1
-- statement:
--   The Tunnell N41 construction uses the pair1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L153-L158
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L153-L158

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.pair1 : (tunnellMap41 source1).1 = (4, 3, 0) := by sorry
