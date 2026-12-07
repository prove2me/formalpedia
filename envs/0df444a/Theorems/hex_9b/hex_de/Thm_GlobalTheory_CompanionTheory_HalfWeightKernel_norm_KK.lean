-- Prove2me | Theorems.hex_9b.hex_de.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_norm_KK
-- name    : GlobalTheory.CompanionTheory.HalfWeightKernel.norm_KK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:43.358683+00:00
-- url     : https://prove2.me/theorems/9bdef4c1-94d1-5fb4-9feb-8b0dd596e73b
-- title:
--   Half Weight Kernel: norm KK
-- statement:
--   The Half Weight Kernel construction uses the norm KK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L24-L45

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

theorem GlobalTheory.CompanionTheory.HalfWeightKernel.norm_KK {α β : ℂ} (h : α.im = β.im) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖KK α β y t‖ = (y ^ 2 + t ^ 2) ^ (-(α + β).re / 2) := by sorry
