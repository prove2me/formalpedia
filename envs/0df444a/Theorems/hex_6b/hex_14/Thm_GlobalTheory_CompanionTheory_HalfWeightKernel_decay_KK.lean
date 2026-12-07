-- Prove2me | Theorems.hex_6b.hex_14.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_decay_KK
-- name    : GlobalTheory.CompanionTheory.HalfWeightKernel.decay_KK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:57.317592+00:00
-- url     : https://prove2.me/theorems/6b148a83-1889-5d31-b76b-1cfc6329b536
-- title:
--   Half Weight Kernel: decay KK
-- statement:
--   The Half Weight Kernel construction uses the decay KK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L121-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L121-L133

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

theorem GlobalTheory.CompanionTheory.HalfWeightKernel.decay_KK {α β : ℂ} (h : α.im = β.im) (hσ : 1 < (α + β).re) {y : ℝ} (hy : 0 < y) :
    KK α β y =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(α + β).re) := by sorry
