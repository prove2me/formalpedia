-- Prove2me | Theorems.hex_da.hex_75.Thm_GlobalTheory_CompanionTheory_RSLocal_main_conv
-- name    : GlobalTheory.CompanionTheory.RSLocal.main_conv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:24.399577+00:00
-- url     : https://prove2.me/theorems/da751f70-caf3-574e-9848-6fc15f94b8c2
-- title:
--   RSLocal: main conv
-- statement:
--   The RSLocal construction uses the main conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L194-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L194-L225

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal NNReal Convolution
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLocal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSLocal.main_conv {ψ : AddChar F Circle} (hψ : IsStd ψ) {c : Fˣ →* ℂˣ} (hc : IsUnit1 c) {s : ℂ} (hs : Strip s)
    {g₁ g₃ : F → ℂ} (h₁ : g₁ ∈ schwartzBruhat F) (h₃ : g₃ ∈ schwartzBruhat F) :
    ∫ a : Fˣ, localFourier (selfDualMeasure ψ) ψ g₁ a * localFourier (selfDualMeasure ψ) ψ g₃ a *
        ((c a : ℂˣ) : ℂ) * mp a s ∂multHaar F =
      ((multHaarConst F).toReal : ℂ) * gam ψ c⁻¹ (1 - s) *
        ∫ p : F × F, g₁ p.1 * g₃ p.2 * chF c⁻¹ (-s) (p.1 + p.2) ∂((selfDualMeasure ψ).prod (selfDualMeasure ψ)) := by sorry
