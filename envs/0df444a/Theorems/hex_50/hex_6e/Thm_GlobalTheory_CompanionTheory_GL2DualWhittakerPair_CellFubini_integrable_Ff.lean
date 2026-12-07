-- Prove2me | Theorems.hex_50.hex_6e.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_CellFubini_integrable_Ff
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini.integrable_Ff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:06.578169+00:00
-- url     : https://prove2.me/theorems/506e79f5-cdd3-5ed5-86de-a45b3e048c27
-- title:
--   Cell Fubini: integrable Ff
-- statement:
--   The Cell Fubini construction uses the integrable Ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftRightPartialFourierIntegralEq.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftRightPartialFourierIntegralEq.lean#L17-L33

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_95.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralGL2EqFiberCoordinates
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_6e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftRightPartialFourierIntegralEq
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.CellFubini.integrable_Ff {ψ : AddChar F Circle} (hψ : IsStd ψ) {f : GL (Fin 2) F → ℂ}
    (hf : Integrable f (LFS.hG ψ)) :
    Integrable (GJTwo.Ff f) (GJTwo.cM ψ) ∧
      ∫ g, f g ∂LFS.hG ψ = ∫ p, GJTwo.Ff f p ∂GJTwo.cM ψ := by sorry
