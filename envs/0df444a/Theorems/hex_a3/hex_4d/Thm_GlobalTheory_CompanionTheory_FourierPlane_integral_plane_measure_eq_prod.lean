-- Prove2me | Theorems.hex_a3.hex_4d.Thm_GlobalTheory_CompanionTheory_FourierPlane_integral_plane_measure_eq_prod
-- name    : GlobalTheory.CompanionTheory.FourierPlane.integral_plane_measure_eq_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:54:15.352488+00:00
-- url     : https://prove2.me/theorems/a34dd8c8-da96-51e4-b850-aaa37ac8b237
-- title:
--   Fourier Plane: integral plane measure eq prod
-- statement:
--   The Fourier Plane construction uses the integral plane measure eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L17-L20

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

theorem GlobalTheory.CompanionTheory.FourierPlane.integral_plane_measure_eq_prod (ψ : AddChar F Circle) (f : (Fin 2 → F) → ℂ) :
    ∫ y, f y ∂LFS.vol2 ψ =
      ∫ p : F × F, f ![p.1, p.2] ∂(selfDualMeasure ψ).prod (selfDualMeasure ψ) := by sorry
