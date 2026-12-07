-- Prove2me | Theorems.hex_86.hex_fe.Thm_GlobalTheory_CompanionTheory_PureTensor_exists_pure_sum
-- name    : GlobalTheory.CompanionTheory.PureTensor.exists_pure_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:13.266742+00:00
-- url     : https://prove2.me/theorems/86fec3c9-5d0c-59ce-9151-d180a110f2dd
-- title:
--   Pure Tensor: exists pure sum
-- statement:
--   The Pure Tensor construction uses the exists pure sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureTensorDecompositionLocal.lean#L128-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureTensorDecompositionLocal.lean#L128-L143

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

theorem GlobalTheory.CompanionTheory.PureTensor.exists_pure_sum {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] {Φ : X × Y → ℂ} (h : IsLocallyConstant Φ)
    (hc : HasCompactSupport Φ) :
    ∃ (n : ℕ) (f : Fin n → X → ℂ) (g : Fin n → Y → ℂ), (∀ i, LCC (f i)) ∧ (∀ i, LCC (g i)) ∧
      ∀ x y, Φ (x, y) = ∑ i, f i x * g i y := by sorry
