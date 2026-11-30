-- Prove2me | Theorems.hex_ca.hex_dc.Thm_TunnellMap_LagrangeGaussTests_lgReduce_equal_norm_reduced
-- name    : TunnellMap.LagrangeGaussTests.lgReduce_equal_norm_reduced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:04:58.563873+00:00
-- url     : https://prove2.me/theorems/cadc943c-416b-55cb-82f5-5fbf2cf975fc
-- title:
--   Lagrange Gauss Tests: lg Reduce equal norm reduced
-- statement:
--   The selected output is reduced.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L110-L113
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L110-L113

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.lgReduce_equal_norm_reduced :
    IsReducedPair (lgReduce ⟨1, 0, 0⟩ ⟨0, 1, 0⟩) := by sorry
