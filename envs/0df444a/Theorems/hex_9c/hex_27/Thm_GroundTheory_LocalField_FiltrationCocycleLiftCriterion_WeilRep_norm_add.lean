-- Prove2me | Theorems.hex_9c.hex_27.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_norm_add
-- name    : GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.norm_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:02:46.652159+00:00
-- url     : https://prove2.me/theorems/9c27ead4-6b97-5819-938d-08167488e90e
-- title:
--   Weil Rep: norm add
-- statement:
--   The Weil Rep construction uses the norm add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/QuadraticAbelian/WeilRepQuadratic.lean#L121-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/QuadraticAbelian/WeilRepQuadratic.lean#L121-L127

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
variable (K E : Type*) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
  [Algebra.IsSeparable K E] [hE : Fact (Module.finrank K E = 2)]
variable {K E}

theorem GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep.norm_add (x y : E) :
    Algebra.norm K (x + y) =
      Algebra.norm K x + Algebra.norm K y + Algebra.trace K E (x * conj K E y) := by sorry
