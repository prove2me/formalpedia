-- Prove2me | Theorems.hex_a9.hex_13.Thm_GlobalTheory_CompanionTheory_RankinSelberg_char_neg_one_inv
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.char_neg_one_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:45.548566+00:00
-- url     : https://prove2.me/theorems/a9137395-7aa2-5798-8277-64df8f82a5f4
-- title:
--   Rankin Selberg: char neg one inv
-- statement:
--   The Rankin Selberg construction uses the char neg one inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFunctionalEquation.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFunctionalEquation.lean#L37-L39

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

theorem GlobalTheory.CompanionTheory.RankinSelberg.char_neg_one_inv (μ : Fˣ →* ℂˣ) : (μ (-1))⁻¹ = μ (-1) := by sorry
