-- Prove2me | Theorems.hex_ba.hex_d2.Thm_TunnellMap_LagrangeGaussTests_lgReduce_equal_norm_cross
-- name    : TunnellMap.LagrangeGaussTests.lgReduce_equal_norm_cross
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:02:47.780635+00:00
-- url     : https://prove2.me/theorems/bad296f8-b303-5977-bb41-49bb56bb3597
-- title:
--   Lagrange Gauss Tests: lg Reduce equal norm cross
-- statement:
--   The equal-norm selection preserves the cross product, hence the underlying
--   source vector.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L97-L100
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L97-L100

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.lgReduce_equal_norm_cross :
    cross (lgReduce ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).1 (lgReduce ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).2 =
      cross ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ := by sorry
