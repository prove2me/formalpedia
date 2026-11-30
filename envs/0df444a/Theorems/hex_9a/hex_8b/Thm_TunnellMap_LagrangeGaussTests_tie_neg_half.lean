-- Prove2me | Theorems.hex_9a.hex_8b.Thm_TunnellMap_LagrangeGaussTests_tie_neg_half
-- name    : TunnellMap.LagrangeGaussTests.tie_neg_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:16:56.522441+00:00
-- url     : https://prove2.me/theorems/9a8b73da-3f84-58ce-8e75-5118cca138cc
-- title:
--   Lagrange Gauss Tests: tie neg half
-- statement:
--   Negative tie `-1/2`: the nearest integer toward zero is `0`, not `-1`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L29-L29
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L29-L29

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.tie_neg_half : nearestQuot (-1) 2 = 0 := by sorry
