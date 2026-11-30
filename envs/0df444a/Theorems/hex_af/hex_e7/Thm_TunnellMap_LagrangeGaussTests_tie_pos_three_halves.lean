-- Prove2me | Theorems.hex_af.hex_e7.Thm_TunnellMap_LagrangeGaussTests_tie_pos_three_halves
-- name    : TunnellMap.LagrangeGaussTests.tie_pos_three_halves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:22:26.224271+00:00
-- url     : https://prove2.me/theorems/afe70e2b-155f-558a-ab1f-6459bef31ff2
-- title:
--   Lagrange Gauss Tests: tie pos three halves
-- statement:
--   Positive tie `3/2`: rounds down to `1`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L32-L32
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L32-L32

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.tie_pos_three_halves : nearestQuot 3 2 = 1 := by sorry
