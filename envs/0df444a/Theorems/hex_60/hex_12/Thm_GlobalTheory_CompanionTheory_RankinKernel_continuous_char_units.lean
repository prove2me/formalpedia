-- Prove2me | Theorems.hex_60.hex_12.Thm_GlobalTheory_CompanionTheory_RankinKernel_continuous_char_units
-- name    : GlobalTheory.CompanionTheory.RankinKernel.continuous_char_units
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:20.645833+00:00
-- url     : https://prove2.me/theorems/6012ffa0-1840-5cd7-bdb7-f4b8c791a45c
-- title:
--   Rankin Kernel: continuous char units
-- statement:
--   The Rankin Kernel construction uses the continuous char units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L51-L56

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinKernel.continuous_char_units {c : Fˣ →* ℂˣ} (hc : Continuous c) (s : ℂ) :
    Continuous fun u : Fˣ => ((c u : ℂˣ) : ℂ) * mp u s := by sorry
