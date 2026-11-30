-- Prove2me | Theorems.hex_4d.hex_f9.Thm_TunnellN41_pair4
-- name    : TunnellN41.pair4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:16:02.135129+00:00
-- url     : https://prove2.me/theorems/4df9bfbf-55b8-541b-ad87-4abc86109397
-- title:
--   Tunnell N41: pair4
-- statement:
--   The Tunnell N41 construction uses the pair4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L174-L179
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L174-L179

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.pair4 : (tunnellMap41 source4).1 = (0, -3, -1) := by sorry
