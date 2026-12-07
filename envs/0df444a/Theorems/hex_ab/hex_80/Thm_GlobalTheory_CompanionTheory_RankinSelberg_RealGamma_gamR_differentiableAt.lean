-- Prove2me | Theorems.hex_ab.hex_80.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_gamR_differentiableAt
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.gamR_differentiableAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:08.816693+00:00
-- url     : https://prove2.me/theorems/ab80ca09-7351-5caf-b581-19467721570a
-- title:
--   Real Gamma: gam R differentiable At
-- statement:
--   The Real Gamma construction uses the gam R differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaBound.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaBound.lean#L62-L68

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

theorem GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.gamR_differentiableAt {k : ℕ} (hk : 1 ≤ k) (δ : Bool) {s : ℂ} (hs : Ad3.R.Strip s) :
    DifferentiableAt ℂ (Ad3.gamR k δ) s := by sorry
