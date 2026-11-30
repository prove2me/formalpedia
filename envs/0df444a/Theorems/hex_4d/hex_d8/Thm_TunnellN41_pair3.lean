-- Prove2me | Theorems.hex_4d.hex_d8.Thm_TunnellN41_pair3
-- name    : TunnellN41.pair3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:13:07.723063+00:00
-- url     : https://prove2.me/theorems/4dd8e0d5-16e8-5d5c-9f36-b601ee4217f8
-- title:
--   Tunnell N41: pair3
-- statement:
--   The Tunnell N41 construction uses the pair3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L167-L172
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L167-L172

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.pair3 : (tunnellMap41 source3).1 = (0, -3, 1) := by sorry
