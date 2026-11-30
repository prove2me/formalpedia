-- Prove2me | Theorems.hex_4c.hex_a9.Thm_TunnellMap_LagrangeGaussTests_tie_neg_five_halves
-- name    : TunnellMap.LagrangeGaussTests.tie_neg_five_halves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:22:36.381057+00:00
-- url     : https://prove2.me/theorems/4ca9f0ee-3514-5aaf-8a98-f7f5a24c71fd
-- title:
--   Lagrange Gauss Tests: tie neg five halves
-- statement:
--   Negative tie `-5/2`: rounds to `-2`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L42-L42
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L42-L42

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.tie_neg_five_halves : nearestQuot (-10) 4 = -2 := by sorry
