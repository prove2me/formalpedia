-- Prove2me | Theorems.hex_b8.hex_9f.Thm_GlobalTheory_CompanionTheory_FourierPlane_inv_one
-- name    : GlobalTheory.CompanionTheory.FourierPlane.inv_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:54:05.272673+00:00
-- url     : https://prove2.me/theorems/b89ff4c9-bc37-5077-9f39-ef43fb4efe85
-- title:
--   Fourier Plane: inv one
-- statement:
--   The Fourier Plane construction uses the inv one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L22-L37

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

theorem GlobalTheory.CompanionTheory.FourierPlane.inv_one {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {f : F → ℂ}
    (hf : f ∈ schwartzBruhat F) (z : F) :
    Integrable (fun u => localFourier (selfDualMeasure ψ) ψ f (-u) * (ψ (u * z) : ℂ)) (selfDualMeasure ψ) ∧
      ∫ u, localFourier (selfDualMeasure ψ) ψ f (-u) * (ψ (u * z) : ℂ) ∂selfDualMeasure ψ = f z := by sorry
