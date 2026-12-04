-- Prove2me | Theorems.hex_be.hex_2e.Thm_PositivityTheory_RgHe_LowestKTypeUnitIntegral_inv_inv_of_haar
-- name    : PositivityTheory.RgHe.LowestKTypeUnitIntegral.inv_inv_of_haar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:12:42.066719+00:00
-- url     : https://prove2.me/theorems/be2e190b-88ee-5b26-9fa0-53065b0236c0
-- title:
--   Lowest KType Unit Integral: inv inv of haar
-- statement:
--   The Lowest KType Unit Integral construction uses the inv inv of haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/OfIntegralHolds.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/OfIntegralHolds.lean#L40-L42

import Definitions.hex_1a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_OccSome
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_d8.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_OfIntegralHolds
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
variable {n : ℕ}

theorem PositivityTheory.RgHe.LowestKTypeUnitIntegral.inv_inv_of_haar {m : ℕ} {ε : Fin m → Bool} (ν : Measure (UJ ε)) [ν.IsHaarMeasure] : ν.IsInvInvariant := by sorry
