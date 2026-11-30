-- Prove2me | Theorems.hex_55.hex_7e.Thm_TunnellMap_Examples41_tunnellMapTotal41_fibre_residual
-- name    : TunnellMap.Examples41.tunnellMapTotal41_fibre_residual
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:04:45.700071+00:00
-- url     : https://prove2.me/theorems/557e717f-9a39-5d4f-9dc5-0c5c34dd9a46
-- title:
--   Examples41: tunnell Map Total41 fibre residual
-- statement:
--   **The complete residual fibre of the public map.**
--   `Φ₄₁⁻¹(4,-3,0) = {(4,-3,0), (-2,-5,1)}`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L59-L63
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L59-L63

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA

theorem TunnellMap.Examples41.tunnellMapTotal41_fibre_residual (p : BRep 41) :
    tunnellMapTotal41 p = targetResidual41 ↔
      p = sourceResidual41a ∨ p = sourceResidual41b := by sorry
