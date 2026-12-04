-- Prove2me | Theorems.hex_82.hex_28.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_coe_conjContinuousAddEquiv
-- name    : GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.coe_conjContinuousAddEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:46.00831+00:00
-- url     : https://prove2.me/theorems/8228c72e-6098-5cdd-a307-160bff46f9f0
-- title:
--   Weil Rep: coe conj Continuous Add Equiv
-- statement:
--   The Weil Rep construction uses the coe conj Continuous Add Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/QuadraticAbelian/WeilRepQuadratic.lean#L176-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/QuadraticAbelian/WeilRepQuadratic.lean#L176-L176

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FiltrationCocycleLiftCriterion
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open ValuativeRel MeasureTheory Measure Topology Filter Polynomial
open scoped NNReal ENNReal
variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra K E] [ValuativeExtension K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
  [hE : Fact (Module.finrank K E = 2)]

theorem GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.coe_conjContinuousAddEquiv : (conjContinuousAddEquiv K E : E → E) = conj K E := by sorry
