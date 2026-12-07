-- Prove2me | Theorems.hex_b5.hex_89.Thm_GlobalTheory_CompanionTheory_RankinSelberg_sign_quot
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.sign_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:16.0481+00:00
-- url     : https://prove2.me/theorems/b58920cf-a9ae-5e80-8b74-880cbf1d76f7
-- title:
--   Rankin Selberg: sign quot
-- statement:
--   The Rankin Selberg construction uses the sign quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFunctionalEquation.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFunctionalEquation.lean#L41-L42

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_02.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFunctionalEquation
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
open scoped ValuativeRel ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinSelberg.sign_quot (μ₁ μ₂ : Fˣ →* ℂˣ) : (((μ₂ * μ₁⁻¹) (-1) : ℂˣ) : ℂ) = (((μ₁ * μ₂) (-1) : ℂˣ) : ℂ) := by sorry
