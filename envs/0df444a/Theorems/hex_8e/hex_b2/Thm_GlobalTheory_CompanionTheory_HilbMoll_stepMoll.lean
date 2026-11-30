-- Prove2me | Theorems.hex_8e.hex_b2.Thm_GlobalTheory_CompanionTheory_HilbMoll_stepMoll
-- name    : GlobalTheory.CompanionTheory.HilbMoll.stepMoll
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:44:40.905296+00:00
-- url     : https://prove2.me/theorems/8eb2f9c6-9fcf-5187-ad45-58b6804a0e7a
-- title:
--   Hilb Moll: step Moll
-- statement:
--   The Hilb Moll construction uses the step Moll property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollifierApproximationHilbert.lean#L30-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollifierApproximationHilbert.lean#L30-L45

import Mathlib
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_23.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollifierApproximationHilbert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ReciprocityTheory.ChartRestriction.DS
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HilbMoll
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.HilbMoll.stepMoll : PositivityTheory.RgDs.Hilb.StepMoll := by sorry
