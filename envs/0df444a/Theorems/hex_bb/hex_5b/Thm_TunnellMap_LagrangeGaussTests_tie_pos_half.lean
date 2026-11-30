-- Prove2me | Theorems.hex_bb.hex_5b.Thm_TunnellMap_LagrangeGaussTests_tie_pos_half
-- name    : TunnellMap.LagrangeGaussTests.tie_pos_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:15:38.734646+00:00
-- url     : https://prove2.me/theorems/bb5be918-ab0c-5cfe-b9a2-88452d136a9a
-- title:
--   Lagrange Gauss Tests: tie pos half
-- statement:
--   Positive tie `1/2`: the nearest integer toward zero is `0`, not `1`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L26-L26
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L26-L26

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.tie_pos_half : nearestQuot 1 2 = 0 := by sorry
