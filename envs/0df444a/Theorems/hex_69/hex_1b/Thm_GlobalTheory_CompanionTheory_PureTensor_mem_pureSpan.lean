-- Prove2me | Theorems.hex_69.hex_1b.Thm_GlobalTheory_CompanionTheory_PureTensor_mem_pureSpan
-- name    : GlobalTheory.CompanionTheory.PureTensor.mem_pureSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:11.706483+00:00
-- url     : https://prove2.me/theorems/691b05a0-2516-5557-acaf-cca42a119d17
-- title:
--   Pure Tensor: mem pure Span
-- statement:
--   The Pure Tensor construction uses the mem pure Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureTensorDecompositionLocal.lean#L59-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureTensorDecompositionLocal.lean#L59-L126

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PureTensor

theorem GlobalTheory.CompanionTheory.PureTensor.mem_pureSpan {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] {Φ : X × Y → ℂ} (h : IsLocallyConstant Φ)
    (hc : HasCompactSupport Φ) : Φ ∈ pureSpan X Y := by sorry
