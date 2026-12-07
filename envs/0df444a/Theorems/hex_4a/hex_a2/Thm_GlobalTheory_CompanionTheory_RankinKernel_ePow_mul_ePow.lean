-- Prove2me | Theorems.hex_4a.hex_a2.Thm_GlobalTheory_CompanionTheory_RankinKernel_ePow_mul_ePow
-- name    : GlobalTheory.CompanionTheory.RankinKernel.ePow_mul_ePow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:03.59681+00:00
-- url     : https://prove2.me/theorems/4aa2f482-5197-5b40-84dd-e75f6f0a289d
-- title:
--   Rankin Kernel: e Pow mul e Pow
-- statement:
--   The Rankin Kernel construction uses the e Pow mul e Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L39-L43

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

theorem GlobalTheory.CompanionTheory.RankinKernel.ePow_mul_ePow (a b : ℝ) (t : F) : ePow a t * ePow b t = ePow (a + b) t := by sorry
