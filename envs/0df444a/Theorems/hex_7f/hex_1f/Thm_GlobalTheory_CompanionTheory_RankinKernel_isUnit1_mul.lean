-- Prove2me | Theorems.hex_7f.hex_1f.Thm_GlobalTheory_CompanionTheory_RankinKernel_isUnit1_mul
-- name    : GlobalTheory.CompanionTheory.RankinKernel.isUnit1_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:03.474893+00:00
-- url     : https://prove2.me/theorems/7f1fe790-19b6-520f-b85a-1e7d64d154a1
-- title:
--   Rankin Kernel: is Unit1 mul
-- statement:
--   The Rankin Kernel construction uses the is Unit1 mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L315-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L315-L321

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

theorem GlobalTheory.CompanionTheory.RankinKernel.isUnit1_mul {α β : Fˣ →* ℂˣ} (hα : IsUnit1 α) (hβ : IsUnit1 β) : IsUnit1 (α * β) := by sorry
