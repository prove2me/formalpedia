-- Prove2me | Theorems.hex_5f.hex_27.Thm_TunnellMap_LagrangeGaussTests_lgReduce_equal_norm_loop
-- name    : TunnellMap.LagrangeGaussTests.lgReduce_equal_norm_loop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:04:20.8921+00:00
-- url     : https://prove2.me/theorems/5f27b563-17a6-5f14-b3e3-41cf2da5ea44
-- title:
--   Lagrange Gauss Tests: lg Reduce equal norm loop
-- statement:
--   A second equal-norm case, reached through the reduction loop rather than
--   immediately: `((2,0,0), (1,1,0))` reduces to a pair of equal-norm vectors, and
--   the lexicographically smaller oriented basis is returned.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L105-L107
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L105-L107

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.lgReduce_equal_norm_loop :
    lgReduce ⟨2, 0, 0⟩ ⟨1, 1, 0⟩ = (⟨1, -1, 0⟩, ⟨1, 1, 0⟩) := by sorry
