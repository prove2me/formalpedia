-- Prove2me | Theorems.hex_99.hex_cb.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Slice_fubini3
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.fubini3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:15.815705+00:00
-- url     : https://prove2.me/theorems/99cbb5f0-64ae-5f98-a9af-29491d82394e
-- title:
--   Slice: fubini3
-- statement:
--   The Slice construction uses the fubini3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftPartialFourierTwistedIntegral.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftPartialFourierTwistedIntegral.lean#L10-L21

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_5e.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftPartialFourierTwistedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.fubini3 {F : Type} [MeasurableSpace F] (μ : Measure F) [SFinite μ] (J : F × F × F → ℂ)
    (hJ : Integrable J (μ.prod (μ.prod μ))) :
    ∫ b, ∫ d, ∫ a, J (a, b, d) ∂μ ∂μ ∂μ = ∫ a, ∫ b, ∫ d, J (a, b, d) ∂μ ∂μ ∂μ := by sorry
