-- Prove2me | Theorems.hex_d5.hex_ee.Thm_GlobalTheory_Theta0MeanCompare_posMean_iff
-- name    : GlobalTheory.Theta0MeanCompare.posMean_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:58:01.339143+00:00
-- url     : https://prove2.me/theorems/d5ee8f6e-2481-54a0-b1d2-48bccab91d76
-- title:
--   Theta0 Mean Compare: pos Mean iff
-- statement:
--   The Theta0 Mean Compare construction uses the pos Mean iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitPosMeanOfPositivePart.lean#L104-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitPosMeanOfPositivePart.lean#L104-L115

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

theorem GlobalTheory.Theta0MeanCompare.posMean_iff : (∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, SignedLogMeans.PosMean C D) ↔ ExplicitPosMean := by sorry
