-- Prove2me | Theorems.hex_91.hex_fc.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_fub
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.fub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:02.698954+00:00
-- url     : https://prove2.me/theorems/91fcfda6-701b-5b63-bc5c-0e5cc8faadb6
-- title:
--   Rankin Selberg Torus Integrals: fub
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the fub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L345-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L345-L358

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.fub (h4 : A4) {ψ : AddChar F Circle} (hψ : IsStd ψ) {ν c : Fˣ →* ℂˣ} (hν : IsUnit1 ν) (hc : IsUnit1 c)
    {s : ℂ} (hs : Strip s) {φ₁ φ₃ : (Fin 2 → F) → ℂ} (hφ₁ : SB φ₁) (hφ₃ : SB φ₃) :
    ∫ t₁, ∫ t₃, Jf ψ ν c s φ₁ φ₃ t₁ t₃ ∂selfDualMeasure ψ ∂selfDualMeasure ψ =
      ∫ p : (Fin 2 → F) × (Fin 2 → F), φ₁ p.1 * conj (φ₃ p.2) * Kr ν c s p.1 ![0, 1] p.2 ∂((m2 ψ).prod (m2 ψ)) := by sorry
