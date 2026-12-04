-- Prove2me | Theorems.hex_94.hex_3d.Thm_PositivityTheory_RgHe_LowestKTypeUnitIntegral_lowest_q_le_rank
-- name    : PositivityTheory.RgHe.LowestKTypeUnitIntegral.lowest_q_le_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:06:05.005646+00:00
-- url     : https://prove2.me/theorems/943d720c-c658-556e-a2f1-682ef58b9b99
-- title:
--   Lowest KType Unit Integral: lowest q le rank
-- statement:
--   The Lowest KType Unit Integral construction uses the lowest q le rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/LowestQLeRank.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/LowestKTypeModels/LowestQLeRank.lean#L12-L15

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

theorem PositivityTheory.RgHe.LowestKTypeUnitIntegral.lowest_q_le_rank {m : ℕ} (ε : Fin m → Bool) : (ReciprocityTheory.ChartRestriction.DS.S7.q0 ε : ℝ) ≤ m := by sorry
