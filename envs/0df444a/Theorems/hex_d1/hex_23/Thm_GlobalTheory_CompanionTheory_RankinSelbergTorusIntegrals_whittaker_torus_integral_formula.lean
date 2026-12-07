-- Prove2me | Theorems.hex_d1.hex_23.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_whittaker_torus_integral_formula
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.whittaker_torus_integral_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:51.987055+00:00
-- url     : https://prove2.me/theorems/d1235fe8-bd08-5e0b-abdb-fe573295f171
-- title:
--   Rankin Selberg Torus Integrals: whittaker torus integral formula
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the whittaker torus integral formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L19-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L19-L66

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

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.whittaker_torus_integral_formula (ψ : AddChar F Circle) (μ₁ μ₂ : Fˣ →* ℂˣ) (φ : (Fin 2 → F) → ℂ) (a : Fˣ) :
    W2 ψ μ₁ μ₂ φ (dg2 a 1) = ((μ₁ a : ℂˣ) : ℂ) * mp a (1 / 2) *
      ∫ u : Fˣ, (((μ₁ u)⁻¹ * μ₂ u : ℂˣ) : ℂ) * pf ψ φ u ((a * u⁻¹ : Fˣ) : F) ∂multHaar F := by sorry
