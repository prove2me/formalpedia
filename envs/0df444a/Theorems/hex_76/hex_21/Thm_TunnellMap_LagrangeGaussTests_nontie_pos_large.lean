-- Prove2me | Theorems.hex_76.hex_21.Thm_TunnellMap_LagrangeGaussTests_nontie_pos_large
-- name    : TunnellMap.LagrangeGaussTests.nontie_pos_large
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:57:10.069874+00:00
-- url     : https://prove2.me/theorems/7621ee6b-e5c8-54f1-a4b1-000decff020c
-- title:
--   Lagrange Gauss Tests: nontie pos large
-- statement:
--   Positive non-tie `7/5 = 1.4`: rounds down to `1`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L53-L53
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L53-L53

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.nontie_pos_large : nearestQuot 7 5 = 1 := by sorry
