-- Prove2me | Theorems.hex_a0.hex_45.Thm_GlobalTheory_CompanionTheory_FourierPlane_exists_pure
-- name    : GlobalTheory.CompanionTheory.FourierPlane.exists_pure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:54:05.674492+00:00
-- url     : https://prove2.me/theorems/a045fb2e-a574-54aa-b348-804f58d89f2d
-- title:
--   Fourier Plane: exists pure
-- statement:
--   The Fourier Plane construction uses the exists pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L105-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L105-L118

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_ea.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationNinthHypothesis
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FourierPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.FourierPlane.exists_pure {φ : (Fin 2 → F) → ℂ} (hφ : φ ∈ GodementSectionLocal.schwartzBruhat2 F) :
    ∃ (n : ℕ) (f g : Fin n → F → ℂ), (∀ i, f i ∈ schwartzBruhat F) ∧ (∀ i, g i ∈ schwartzBruhat F) ∧
      φ = fun y => ∑ i, f i (y 0) * g i (y 1) := by sorry
