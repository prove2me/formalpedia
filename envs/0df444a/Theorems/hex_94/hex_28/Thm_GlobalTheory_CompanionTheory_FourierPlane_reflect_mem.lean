-- Prove2me | Theorems.hex_94.hex_28.Thm_GlobalTheory_CompanionTheory_FourierPlane_reflect_mem
-- name    : GlobalTheory.CompanionTheory.FourierPlane.reflect_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:54:29.917591+00:00
-- url     : https://prove2.me/theorems/94284313-2e14-58db-8e79-6e0c5673e0c7
-- title:
--   Fourier Plane: reflect mem
-- statement:
--   The Fourier Plane construction uses the reflect mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationNinthHypothesis.lean#L100-L101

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

theorem GlobalTheory.CompanionTheory.FourierPlane.reflect_mem {a : F → ℂ} (ha : a ∈ schwartzBruhat F) : (fun x => a (-x)) ∈ schwartzBruhat F := by sorry
