-- Prove2me | Theorems.hex_48.hex_c8.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_main
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:49:41.04081+00:00
-- url     : https://prove2.me/theorems/48c8b2f0-dfbb-5dd0-be74-a5c151e452fd
-- title:
--   Jac: main
-- statement:
--   The Jac construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierWeylTransposeInverse.lean#L136-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierWeylTransposeInverse.lean#L136-L162

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_f2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverse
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac
open scoped NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.main : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle),
    IsStd ψ → ∀ (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h z : GL (Fin 2) F),
    dFT ψ Φ (tinv (dg2 (-1) (-1) * z)⁻¹ * w2 * h).val
        (((dg2 (-1) (-1) * z)⁻¹ : GL (Fin 2) F).val *ᵥ e1) =
      mp (GeneralLinearGroup.det z) (-2) * mp (GeneralLinearGroup.det h) (-2) *
        Rpart ψ (Pf Φ h z) := by sorry
