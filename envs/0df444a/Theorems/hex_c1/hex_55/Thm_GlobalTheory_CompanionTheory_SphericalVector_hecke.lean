-- Prove2me | Theorems.hex_c1.hex_55.Thm_GlobalTheory_CompanionTheory_SphericalVector_hecke
-- name    : GlobalTheory.CompanionTheory.SphericalVector.hecke
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:01.330427+00:00
-- url     : https://prove2.me/theorems/c155b221-bcec-555e-ae5e-98a0ef8f257b
-- title:
--   Spherical Vector: hecke
-- statement:
--   The Spherical Vector construction uses the hecke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOneUnramified.lean#L330-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOneUnramified.lean#L330-L377

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_6a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacter
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_2a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOneUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2 Ad3.R
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphericalVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SphericalVector.hecke {ψ : AddChar F Circle} (hψ : IsStd ψ) {μ₁ μ₂ : Fˣ →* ℂˣ} (h₁ : IsUnit1 μ₁)
    (h₂ : IsUnit1 μ₂) (u₁ : IsUnramifiedChar μ₁) (u₂ : IsUnramifiedChar μ₂)
    {ϖ : Fˣ} {B : Finset F} (hR : Reps ϖ B) (hq : B.card = residueCard F) (g : GL (Fin 2) F) :
    ∑ b ∈ B, W2 ψ μ₁ μ₂ ind0 (g * upm ϖ b) + W2 ψ μ₁ μ₂ ind0 (g * dg2 1 ϖ) =
      ((Real.sqrt (residueCard F) : ℝ) * (((μ₁ (unifUnit F) : ℂˣ) : ℂ) + ((μ₂ (unifUnit F) : ℂˣ) : ℂ))) *
        W2 ψ μ₁ μ₂ ind0 g := by sorry
