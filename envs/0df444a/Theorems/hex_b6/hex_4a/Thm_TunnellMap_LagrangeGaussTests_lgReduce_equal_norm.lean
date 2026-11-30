-- Prove2me | Theorems.hex_b6.hex_4a.Thm_TunnellMap_LagrangeGaussTests_lgReduce_equal_norm
-- name    : TunnellMap.LagrangeGaussTests.lgReduce_equal_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:56:55.828003+00:00
-- url     : https://prove2.me/theorems/b64ad072-6373-5c50-9868-0ac29fb1df01
-- title:
--   Lagrange Gauss Tests: lg Reduce equal norm
-- statement:
--   The pair `((1,0,0), (0,1,0))` is already reduced and its two vectors have
--   equal norm.  The oriented swap `((0,1,0), (-1,0,0))` is lexicographically
--   smaller, so it is the selected output.  The reduction loop is defined by
--   well-founded recursion, so the kernel evaluates it through the fuelled mirror
--   `lgReduceK`, which is proved equal to it.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L91-L93
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L91-L93

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.lgReduce_equal_norm :
    lgReduce ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ = (⟨0, 1, 0⟩, ⟨-1, 0, 0⟩) := by sorry
