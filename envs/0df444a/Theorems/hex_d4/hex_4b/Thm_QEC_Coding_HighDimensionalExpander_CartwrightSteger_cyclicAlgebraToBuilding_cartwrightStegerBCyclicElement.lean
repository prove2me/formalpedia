-- Prove2me | Theorems.hex_d4.hex_4b.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_cyclicAlgebraToBuilding_cartwrightStegerBCyclicElement
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.cyclicAlgebraToBuilding_cartwrightStegerBCyclicElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T00:07:35.202293+00:00
-- url     : https://prove2.me/theorems/d44bfe06-e3fb-48e0-b26b-f5af56631ed0
-- title:
--   Cartwright Steger: cyclic Algebra To Building cartwright Steger BCyclic Element
-- statement:
--   The Cartwright Steger construction uses the cyclic Algebra To Building cartwright Steger BCyclic Element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Building/BuildingCyclicAlgebra.lean#L561-L571
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Building/BuildingCyclicAlgebra.lean#L561-L571

import Definitions.hex_c7.hex_33.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_CyclicAlgebraBasis
import Definitions.hex_82.hex_8a.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_BuildingSkewRepresentation
import Definitions.hex_bd.hex_70.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_BuildingCyclicAlgebra
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.cyclicAlgebraToBuilding_cartwrightStegerBCyclicElement
    (P : BasePrime) (r : Rank) :
    cyclicAlgebraToBuilding P r (cartwrightStegerBCyclicElement P r) =
      buildingBMatrix P r := by sorry
