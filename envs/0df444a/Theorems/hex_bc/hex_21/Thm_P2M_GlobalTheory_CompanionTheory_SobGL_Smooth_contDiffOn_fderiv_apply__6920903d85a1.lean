-- Prove2me | Theorems.hex_bc.hex_21.Thm_P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_contDiffOn_fderiv_apply__6920903d85a1
-- name    : P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_contDiffOn_fderiv_apply__6920903d85a1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:07:16.136939+00:00
-- url     : https://prove2.me/theorems/bc21c939-0e9b-56dd-82e5-10a0954477dd
-- title:
--   P2 M Global Theory Companion Theory Sob GL Smooth cont Diff On fderiv apply  6920903d85a1: P2 M Global Theory Companion Theory Sob GL Smooth cont Diff On fderiv apply  6920903d85a1
-- statement:
--   The P2 M Global Theory Companion Theory Sob GL Smooth cont Diff On fderiv apply  6920903d85a1 construction uses the P2 M Global Theory Companion Theory Sob GL Smooth cont Diff On fderiv apply  6920903d85a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartAndRightWordsSmooth.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartAndRightWordsSmooth.lean#L27-L32

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.Smooth

theorem P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_contDiffOn_fderiv_apply__6920903d85a1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) {A : E → E} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun g => fderiv ℝ f g (A g)) U := by sorry

alias «GlobalTheory».«CompanionTheory».«SobGL».«Smooth».«contDiffOn_fderiv_apply'» := P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_contDiffOn_fderiv_apply__6920903d85a1
