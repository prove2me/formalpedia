-- Prove2me | Theorems.hex_c0.hex_b8.Thm_TunnellMap_LagrangeGaussTests_lgQuot_tie_neg
-- name    : TunnellMap.LagrangeGaussTests.lgQuot_tie_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:00:22.867523+00:00
-- url     : https://prove2.me/theorems/c0b8512f-350a-5c70-b489-4d71d2c9e104
-- title:
--   Lagrange Gauss Tests: lg Quot tie neg
-- statement:
--   `⟨u,v⟩ / ⟨u,u⟩ = -1/2` for `u = (1,1,0)`, `v = (-1,0,0)`: the tie rounds to
--   `0`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L72-L72
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L72-L72

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.lgQuot_tie_neg : lgQuot ⟨1, 1, 0⟩ ⟨-1, 0, 0⟩ = 0 := by sorry
