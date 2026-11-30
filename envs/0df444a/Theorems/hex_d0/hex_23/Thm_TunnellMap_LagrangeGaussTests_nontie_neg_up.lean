-- Prove2me | Theorems.hex_d0.hex_23.Thm_TunnellMap_LagrangeGaussTests_nontie_neg_up
-- name    : TunnellMap.LagrangeGaussTests.nontie_neg_up
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:58:52.361317+00:00
-- url     : https://prove2.me/theorems/d0234c7c-0cd6-50d7-be1d-c422d1681c6d
-- title:
--   Lagrange Gauss Tests: nontie neg up
-- statement:
--   Negative non-tie `-2/5 = -0.4`: rounds up to `0`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L59-L59
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L59-L59

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.nontie_neg_up : nearestQuot (-2) 5 = 0 := by sorry
