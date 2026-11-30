-- Prove2me | Theorems.hex_5d.hex_a0.Thm_TunnellN41_fibre_residual_41
-- name    : TunnellN41.fibre_residual_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:09:43.773748+00:00
-- url     : https://prove2.me/theorems/5da0c333-f46d-4a96-a2ea-b9b7d6c753bb
-- title:
--   Tunnell N41: fibre residual 41
-- statement:
--   **The complete fibre of the stable-matching lane.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L221-L233
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L221-L233

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
import Theorems.hex_fc.hex_15.Thm_TunnellMap_Examples41_fibre_residual_41

set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.fibre_residual_41 (p : BRep 41) :
    tunnellMap41 p = targetResidual ↔
      p = sourceResidualEven ∨ p = sourceResidualOdd := by sorry
