-- Prove2me | Theorems.hex_78.hex_b8.Thm_GlobalTheory_CompanionTheory_RSLocal_chF_units
-- name    : GlobalTheory.CompanionTheory.RSLocal.chF_units
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:18.062997+00:00
-- url     : https://prove2.me/theorems/78b8360e-d987-5049-af07-907449e2d794
-- title:
--   RSLocal: ch F units
-- statement:
--   The RSLocal construction uses the ch F units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L170-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L170-L175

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

theorem GlobalTheory.CompanionTheory.RSLocal.chF_units (c : Fˣ →* ℂˣ) (s : ℂ) (u : Fˣ) :
    chF c s u * mp u 1 = ((c u : ℂˣ) : ℂ) * ((modulus (u : F) : ℝ) : ℂ) ^ (s + 1) := by sorry
