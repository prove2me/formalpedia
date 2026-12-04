-- Prove2me | Theorems.hex_a7.hex_3b.Thm_PositivityTheory_RgHe_LowestKTypeUnitIntegral_models_holds
-- name    : PositivityTheory.RgHe.LowestKTypeUnitIntegral.models_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:06:08.776909+00:00
-- url     : https://prove2.me/theorems/a73b6b80-0c79-50ff-9afe-e8135e3e0d15
-- title:
--   Lowest KType Unit Integral: models holds
-- statement:
--   The Lowest KType Unit Integral construction uses the models holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/LowestQLeRank.lean#L17-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/LowestQLeRank.lean#L17-L57

import Definitions.hex_d8.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_OfIntegralHolds
import Definitions.hex_39.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_LowestQLeRank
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
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.MainNotions.BridgeCSchur

theorem PositivityTheory.RgHe.LowestKTypeUnitIntegral.models_holds : Models := by sorry
