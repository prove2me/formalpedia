-- Prove2me | Theorems.hex_cd.hex_d7.Thm_GlobalTheory_CompanionTheory_RSKernel_isUnit1_inv
-- name    : GlobalTheory.CompanionTheory.RSKernel.isUnit1_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:37.604024+00:00
-- url     : https://prove2.me/theorems/cdd78214-9822-55b2-811b-5504462b3c54
-- title:
--   RSKernel: is Unit1 inv
-- statement:
--   The RSKernel construction uses the is Unit1 inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFunctionalEquationOfTwoVariable.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFunctionalEquationOfTwoVariable.lean#L106-L107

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

theorem GlobalTheory.CompanionTheory.RSKernel.isUnit1_inv {μ : Fˣ →* ℂˣ} (h : IsUnit1 μ) : IsUnit1 μ⁻¹ := by sorry
