-- Prove2me | Theorems.hex_6e.hex_0e.Thm_GlobalTheory_CompanionTheory_SobGL_Chart_contDiffOn_fderiv_const
-- name    : GlobalTheory.CompanionTheory.SobGL.Chart.contDiffOn_fderiv_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:19:33.102065+00:00
-- url     : https://prove2.me/theorems/6e0e6923-f1f3-525c-8f55-81dc44933d94
-- title:
--   Chart: cont Diff On fderiv const
-- statement:
--   The Chart construction uses the cont Diff On fderiv const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartPartialEqRightWord.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartPartialEqRightWord.lean#L42-L46

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_15.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartPartialEqRightWord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.Chart

theorem GlobalTheory.CompanionTheory.SobGL.Chart.contDiffOn_fderiv_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) (v : E) : ContDiffOn ℝ ∞ (fun g => fderiv ℝ f g v) U := by sorry
