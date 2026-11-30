-- Prove2me | Theorems.hex_4a.hex_e6.Thm_TunnellMap_Examples41_fullTrace_s2_41
-- name    : TunnellMap.Examples41.fullTrace_s2_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:38:33.682587+00:00
-- url     : https://prove2.me/theorems/4ae689b3-2004-56fc-9bce-0ece54d0f5ac
-- title:
--   Examples41: full Trace s2 41
-- statement:
--   **The complete generated preference row of `s2`.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L54-L63
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L54-L63

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.fullTrace_s2_41 :
    fullTrace s2 (framesExec squarefree41 s2) =
      [⟨key41 5 1 (-1) 1, ⟨-4, -3, 0⟩, -1⟩,
       ⟨key41 5 1 1 1, ⟨0, -3, 4⟩, -1⟩,
       ⟨key41 20 1 (-4) 1, ⟨-4, 3, 0⟩, -1⟩,
       ⟨key41 20 1 4 1, ⟨0, -3, -4⟩, 1⟩] := by sorry
