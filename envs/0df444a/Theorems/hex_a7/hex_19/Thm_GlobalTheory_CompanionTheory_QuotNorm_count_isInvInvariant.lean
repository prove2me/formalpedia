-- Prove2me | Theorems.hex_a7.hex_19.Thm_GlobalTheory_CompanionTheory_QuotNorm_count_isInvInvariant
-- name    : GlobalTheory.CompanionTheory.QuotNorm.count_isInvInvariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:38:40.106487+00:00
-- url     : https://prove2.me/theorems/a719ee64-cb5d-5334-af45-eb958bd437db
-- title:
--   Quot Norm: count is Inv Invariant
-- statement:
--   The Quot Norm construction uses the count is Inv Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CountIsInvInvariant.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CountIsInvInvariant.lean#L12-L18

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_39.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountIsInvInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotNorm

theorem GlobalTheory.CompanionTheory.QuotNorm.count_isInvInvariant {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    [MeasurableSingletonClass G] (H : Subgroup G) : (Measure.count : Measure H).IsInvInvariant := by sorry
