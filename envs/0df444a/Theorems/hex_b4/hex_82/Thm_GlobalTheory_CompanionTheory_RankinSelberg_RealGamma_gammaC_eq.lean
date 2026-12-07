-- Prove2me | Theorems.hex_b4.hex_82.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_gammaC_eq
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.gammaC_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:47.226749+00:00
-- url     : https://prove2.me/theorems/b482b9aa-81d0-55e0-b206-12a92896a40e
-- title:
--   Real Gamma: gamma C eq
-- statement:
--   The Real Gamma construction uses the gamma C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaBound.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaBound.lean#L16-L17

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_60.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.RealGamma

theorem GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.gammaC_eq : Gammaℂ = fun s => Gammaℝ s * Gammaℝ (s + 1) := by sorry
