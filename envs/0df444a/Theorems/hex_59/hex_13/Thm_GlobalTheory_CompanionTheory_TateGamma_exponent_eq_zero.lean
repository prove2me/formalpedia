-- Prove2me | Theorems.hex_59.hex_13.Thm_GlobalTheory_CompanionTheory_TateGamma_exponent_eq_zero
-- name    : GlobalTheory.CompanionTheory.TateGamma.exponent_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:37.572487+00:00
-- url     : https://prove2.me/theorems/59134f1c-a58d-5c2c-b406-e2b447082742
-- title:
--   Tate Gamma: exponent eq zero
-- statement:
--   The Tate Gamma construction uses the exponent eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaFactor.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaFactor.lean#L12-L13

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_48.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.LocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateGamma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.TateGamma.exponent_eq_zero {c : Fˣ →* ℂˣ} (hc : Ad3.IsUnit1 c) : quasiCharExponent c = 0 := by sorry
