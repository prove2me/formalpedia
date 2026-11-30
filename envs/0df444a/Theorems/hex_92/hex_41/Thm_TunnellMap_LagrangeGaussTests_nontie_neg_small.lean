-- Prove2me | Theorems.hex_92.hex_41.Thm_TunnellMap_LagrangeGaussTests_nontie_neg_small
-- name    : TunnellMap.LagrangeGaussTests.nontie_neg_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:57:22.137867+00:00
-- url     : https://prove2.me/theorems/9241aa83-f888-5c5a-923e-861a58880a29
-- title:
--   Lagrange Gauss Tests: nontie neg small
-- statement:
--   Negative non-tie `-3/5 = -0.6`: rounds down to `-1`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L56-L56
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L56-L56

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.nontie_neg_small : nearestQuot (-3) 5 = -1 := by sorry
