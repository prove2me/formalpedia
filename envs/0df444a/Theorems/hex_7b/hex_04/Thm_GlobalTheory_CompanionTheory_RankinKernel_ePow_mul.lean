-- Prove2me | Theorems.hex_7b.hex_04.Thm_GlobalTheory_CompanionTheory_RankinKernel_ePow_mul
-- name    : GlobalTheory.CompanionTheory.RankinKernel.ePow_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:26.196152+00:00
-- url     : https://prove2.me/theorems/7b04439b-1e74-5bf1-877c-1fa48746323f
-- title:
--   Rankin Kernel: e Pow mul
-- statement:
--   The Rankin Kernel construction uses the e Pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L25-L32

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

theorem GlobalTheory.CompanionTheory.RankinKernel.ePow_mul (a : ℝ) (x y : F) : ePow a (x * y) = ePow a x * ePow a y := by sorry
