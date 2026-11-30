-- Prove2me | Theorems.hex_92.hex_20.Thm_TunnellN41_daTrace41_nonaccepting
-- name    : TunnellN41.daTrace41_nonaccepting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:53:57.708137+00:00
-- url     : https://prove2.me/theorems/9220b677-0a97-5aec-8b5b-84dfb5d9b834
-- title:
--   Tunnell N41: da Trace41 nonaccepting
-- statement:
--   **Exactly two events are not free-target acceptances.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L282-L284
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L282-L284

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.daTrace41_nonaccepting :
    (daTrace41.filter fun e => !e.accepted).length = 2 := by sorry
