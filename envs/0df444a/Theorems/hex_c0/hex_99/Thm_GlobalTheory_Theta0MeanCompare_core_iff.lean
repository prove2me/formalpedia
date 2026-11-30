-- Prove2me | Theorems.hex_c0.hex_99.Thm_GlobalTheory_Theta0MeanCompare_core_iff
-- name    : GlobalTheory.Theta0MeanCompare.core_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:57:59.882029+00:00
-- url     : https://prove2.me/theorems/c0994fdc-5e67-5f67-b03a-def8eb430332
-- title:
--   Theta0 Mean Compare: core iff
-- statement:
--   The Theta0 Mean Compare construction uses the core iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitPosMeanOfPositivePart.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitPosMeanOfPositivePart.lean#L117-L121

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_ad.hex_08.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AbsoluteLogMeanBounds
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitPosMeanOfPositivePart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Theta0MeanCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.Theta0MeanCompare.core_iff :
    (SignedLogMeans.Theta0SignedMean ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, SignedLogMeans.PosMeanLeC C D) ↔ AbsoluteLogMeanBounds.ThetaNullMean := by sorry
