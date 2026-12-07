-- Prove2me | Theorems.hex_b9.hex_83.Thm_GlobalTheory_CompanionTheory_RSPlane_key_one
-- name    : GlobalTheory.CompanionTheory.RSPlane.key_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:14.685476+00:00
-- url     : https://prove2.me/theorems/b983cadb-2824-58fc-a115-a74f9527d65b
-- title:
--   RSPlane: key one
-- statement:
--   The RSPlane construction uses the key one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergSeventhOfSecond.lean#L109-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergSeventhOfSecond.lean#L109-L121

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_29.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerPureTensorFormula
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_71.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSeventhOfSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R Ad3.SchwartzSpaceL2
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSPlane.key_one {ψ : AddChar F Circle} (hψ : IsStd ψ) {C : ℂ} (hC0 : C ≠ 0)
    (hC : ∀ G : F → ℂ, ∫ a : Fˣ, G a * mp a 1 ∂multHaar F = C * ∫ t, G t ∂selfDualMeasure ψ)
    {χ : Fˣ →* ℂˣ} (hχ : IsUnit1 χ) {g : F → ℂ} (hg : g ∈ schwartzBruhat F) {s : ℂ} (hs : Strip s) :
    ∫ t, localFourier (selfDualMeasure ψ) ψ g t * chF χ⁻¹ (-s) t ∂selfDualMeasure ψ =
      gam ψ χ s * ∫ t, g t * chF χ (s - 1) t ∂selfDualMeasure ψ := by sorry
