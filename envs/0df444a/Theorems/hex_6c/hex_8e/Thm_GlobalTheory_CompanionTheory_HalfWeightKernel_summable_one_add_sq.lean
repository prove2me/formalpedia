-- Prove2me | Theorems.hex_6c.hex_8e.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_summable_one_add_sq
-- name    : GlobalTheory.CompanionTheory.HalfWeightKernel.summable_one_add_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:28.348528+00:00
-- url     : https://prove2.me/theorems/6c8eca0f-07e4-5187-bd45-2379c67db611
-- title:
--   Half Weight Kernel: summable one add sq
-- statement:
--   The Half Weight Kernel construction uses the summable one add sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L88-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L88-L101

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_67.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOneAddSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex MeasureTheory Filter Asymptotics
open scoped FourierTransform Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightKernel

theorem GlobalTheory.CompanionTheory.HalfWeightKernel.summable_one_add_sq {σ : ℝ} (hσ : 1 < σ) :
    Summable fun j : ℤ => (1 + (j : ℝ) ^ 2) ^ (-σ / 2) := by sorry
