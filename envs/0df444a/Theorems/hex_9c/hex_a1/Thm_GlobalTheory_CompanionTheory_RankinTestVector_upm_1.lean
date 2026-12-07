-- Prove2me | Theorems.hex_9c.hex_a1.Thm_GlobalTheory_CompanionTheory_RankinTestVector_upm_1
-- name    : GlobalTheory.CompanionTheory.RankinTestVector.upm_1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:24.452612+00:00
-- url     : https://prove2.me/theorems/9ca1d243-3d6c-544c-b4df-7e6323e6addf
-- title:
--   Rankin Test Vector: upm 1
-- statement:
--   The Rankin Test Vector construction uses the upm 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L350-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L350-L352

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinTestVector.upm_1 (ϖ : Fˣ) (b : F) (r : Fin 2 → F) :
    (r ᵥ* ((Ad3.R.upm ϖ b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 1 = r 0 * b + r 1 := by sorry
