-- Prove2me | Theorems.hex_d5.hex_74.Thm_TunnellMap_reduceFrame_z
-- name    : TunnellMap.reduceFrame_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:57:20.938471+00:00
-- url     : https://prove2.me/theorems/d574ead5-a77a-4a61-8dac-dabd2d7df244
-- title:
--   Tunnell Map: reduce Frame z
-- statement:
--   The Tunnell Map construction uses the reduce Frame z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGauss.lean#L305-L306
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGauss.lean#L305-L306

import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Definitions.hex_81.hex_3e.Def_TunnellMap_ReducedBasisBound
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
set_option autoImplicit true
open TunnellMap
open OrderedGenerator
variable {p : Triple}

theorem TunnellMap.reduceFrame_z (F : OrthogonalFrame p) :
    (reduceFrame F).z = F.z := by sorry

attribute [defeq] TunnellMap.reduceFrame_z
