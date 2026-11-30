-- Prove2me | Theorems.hex_80.hex_cc.Thm_TunnellMap_LagrangeGaussTests_lgNext_tie_pos
-- name    : TunnellMap.LagrangeGaussTests.lgNext_tie_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:02:32.395328+00:00
-- url     : https://prove2.me/theorems/80cca311-6e9d-5e58-b291-b8cc8fdaf225
-- title:
--   Lagrange Gauss Tests: lg Next tie pos
-- statement:
--   The tie is genuinely visible in the reduction step: with ties toward zero
--   the reduced vector is `v` itself.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L82-L82
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L82-L82

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.lgNext_tie_pos : lgNext ⟨1, 1, 0⟩ ⟨1, 0, 0⟩ = ⟨1, 0, 0⟩ := by sorry
