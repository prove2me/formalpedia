-- Prove2me | Theorems.hex_c9.hex_70.Thm_GlobalTheory_CompanionTheory_PureTensorFourier_mem_pi_of_mem
-- name    : GlobalTheory.CompanionTheory.PureTensorFourier.mem_pi_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:02.311023+00:00
-- url     : https://prove2.me/theorems/c970ebeb-992b-52de-b702-5870f7ac1eba
-- title:
--   Pure Tensor Fourier: mem pi of mem
-- statement:
--   The Pure Tensor Fourier construction uses the mem pi of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationThirdHypothesis.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationThirdHypothesis.lean#L20-L22

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_94.hex_f8.Def_GroundTheory_HeightsAndTheta_Theta_WeilBox
import Definitions.hex_5d.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellKernelBoundedSupport
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_19.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationThirdHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GroundTheory.Heights₂.Theta
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PureTensorFourier
open GlobalTheory.CompanionTheory.BigCell.PhdSupp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.PureTensorFourier.mem_pi_of_mem {f : (Fin 2 → F) → ℂ} (h : f ∈ GodementSectionLocal.schwartzBruhat2 F) :
    f ∈ schwartzBruhatPi F (Fin 2) := by sorry
