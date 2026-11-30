-- Prove2me | Theorems.hex_5f.hex_09.Thm_TunnellMap_Examples41_tunnellMapTotal41_fibre_direct
-- name    : TunnellMap.Examples41.tunnellMapTotal41_fibre_direct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:03:27.630135+00:00
-- url     : https://prove2.me/theorems/5f096da1-d711-5b32-93de-889ab4f83329
-- title:
--   Examples41: tunnell Map Total41 fibre direct
-- statement:
--   **The complete direct fibre of the public map.**
--   `Φ₄₁⁻¹(2,-1,1) = {(2,-1,2), (-4,-1,1)}`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L51-L55
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L51-L55

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA

theorem TunnellMap.Examples41.tunnellMapTotal41_fibre_direct (p : BRep 41) :
    tunnellMapTotal41 p = targetDirect41 ↔
      p = sourceDirect41a ∨ p = sourceDirect41b := by sorry
