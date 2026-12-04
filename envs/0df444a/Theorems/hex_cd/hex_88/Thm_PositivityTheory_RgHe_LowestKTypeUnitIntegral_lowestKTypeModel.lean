-- Prove2me | Theorems.hex_cd.hex_88.Thm_PositivityTheory_RgHe_LowestKTypeUnitIntegral_lowestKTypeModel
-- name    : PositivityTheory.RgHe.LowestKTypeUnitIntegral.lowestKTypeModel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:22:35.762844+00:00
-- url     : https://prove2.me/theorems/cd888665-d0cc-5437-9a9c-88a61bf34ca4
-- title:
--   Lowest KType Unit Integral: lowest KType Model
-- statement:
--   The Lowest KType Unit Integral construction uses the lowest KType Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/LowestKTypeModel.lean#L13-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/LowestKTypeModel.lean#L13-L151

import Definitions.hex_2e.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_ApplyNeZero
import Definitions.hex_e1.hex_b8.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_KFiniteWordBoundIndefUnitary
import Definitions.hex_49.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_LowestKTypeModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.LowestKTypeUnitIntegral
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.MainNotions.BridgeCSchur CompanionTheory.D.Upq.Sm

theorem PositivityTheory.RgHe.LowestKTypeUnitIntegral.lowestKTypeModel : Seed := by sorry
