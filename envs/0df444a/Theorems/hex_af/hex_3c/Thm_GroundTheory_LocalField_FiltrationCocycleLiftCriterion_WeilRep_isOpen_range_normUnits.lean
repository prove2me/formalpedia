-- Prove2me | Theorems.hex_af.hex_3c.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_isOpen_range_normUnits
-- name    : GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.isOpen_range_normUnits
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:04:15.016182+00:00
-- url     : https://prove2.me/theorems/af3c0b15-74bf-5b75-9602-3727f8df6ecd
-- title:
--   Weil Rep: is Open range norm Units
-- statement:
--   The Weil Rep construction uses the is Open range norm Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/QuadraticAbelian/WeilRepQuadratic.lean#L243-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/QuadraticAbelian/WeilRepQuadratic.lean#L243-L244

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Theorems.hex_13.hex_48.Thm_GroundTheory_LocalField_isOpen_range_normUnits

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

theorem GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.isOpen_range_normUnits : IsOpen ((normUnits K E).range : Set Kˣ) := by sorry
