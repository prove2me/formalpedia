-- Prove2me | Theorems.hex_ad.hex_2b.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Slice_mul_Lpart
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.mul_Lpart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:54.707119+00:00
-- url     : https://prove2.me/theorems/ad2bf9d9-d997-5da3-8f20-84290adafc44
-- title:
--   Slice: mul Lpart
-- statement:
--   The Slice construction uses the mul Lpart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftPartialFourierTwistedIntegral.lean#L50-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftPartialFourierTwistedIntegral.lean#L50-L87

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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Slice.mul_Lpart {ψ : AddChar F Circle} (hψ : Continuous ψ) {p : Matrix (Fin 2) (Fin 2) F → ℂ} (hp : SB2 p) (u : F) :
    (ψ u : ℂ) * Lpart ψ (fun M => p ((uni2 (-u)).val * M)) =
      ∫ d, ∫ a, J ψ p (a, -u, d) ∂selfDualMeasure ψ ∂selfDualMeasure ψ := by sorry
