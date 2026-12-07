-- Prove2me | Theorems.hex_63.hex_d7.Thm_GlobalTheory_CompanionTheory_RSKernel_kr_right
-- name    : GlobalTheory.CompanionTheory.RSKernel.kr_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:20.406942+00:00
-- url     : https://prove2.me/theorems/63d7a990-91ae-514f-b5a6-053036e31452
-- title:
--   RSKernel: kr right
-- statement:
--   The RSKernel construction uses the kr right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFunctionalEquationOfTwoVariable.lean#L119-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFunctionalEquationOfTwoVariable.lean#L119-L124

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_62.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfTrivialInteger
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_81.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFunctionalEquationOfTwoVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RSKernel.kr_right (ν c : Fˣ →* ℂˣ) (s : ℂ) (r₁ r₃ v : Fin 2 → F) :
    Kr ν c s r₁ (mt r₁ r₃ *ᵥ v) r₃ = (((ν⁻¹ * c) (-1) : ℂˣ) : ℂ) *
      (chF (ν * c) (s - 1) (dt r₁ r₃) * chF (ν⁻¹ * c) (s - 1) (dt r₁ r₃) * chF c⁻¹ (-s) (dt r₁ r₃)) *
      (chF (ν⁻¹ * c) (s - 1) (v 0) * chF (ν * c) (s - 1) (v 1)) := by sorry
