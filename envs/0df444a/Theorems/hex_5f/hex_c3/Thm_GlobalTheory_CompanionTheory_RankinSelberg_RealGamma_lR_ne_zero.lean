-- Prove2me | Theorems.hex_5f.hex_c3.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_lR_ne_zero
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.lR_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:31.072974+00:00
-- url     : https://prove2.me/theorems/5fc37360-3624-5c8c-9663-d6639d1fc38b
-- title:
--   Real Gamma: l R ne zero
-- statement:
--   The Real Gamma construction uses the l R ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaBound.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaBound.lean#L52-L53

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

theorem GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.lR_ne_zero {k : ℕ} (hk : 1 ≤ k) (δ : Bool) {s : ℂ} (hs : 0 < s.re) : Ad3.lR k δ s ≠ 0 := by sorry
