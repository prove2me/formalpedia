-- Prove2me | Theorems.hex_72.hex_d7.Thm_GlobalTheory_CompanionTheory_LFUDom_digitSum_mul_zpow
-- name    : GlobalTheory.CompanionTheory.LFUDom.digitSum_mul_zpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:43.599579+00:00
-- url     : https://prove2.me/theorems/72d78031-5015-5252-95be-31127e97a178
-- title:
--   LFUDom: digit Sum mul zpow
-- statement:
--   The LFUDom construction uses the digit Sum mul zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DigitCharacterSumValues.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DigitCharacterSumValues.lean#L68-L74

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_4d.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DigitCharacterSumValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.LFUDom.digitSum_mul_zpow (j : ℕ) (c : Fin j → 𝓀[F]) (m : ℤ) :
    digitSum F j c * (GLnLocal.uniformizer F : F) ^ m =
      ∑ t : Fin j, (residueLift F (c t) : F) * (GLnLocal.uniformizer F : F) ^ (((t : ℕ) : ℤ) + m) := by sorry
