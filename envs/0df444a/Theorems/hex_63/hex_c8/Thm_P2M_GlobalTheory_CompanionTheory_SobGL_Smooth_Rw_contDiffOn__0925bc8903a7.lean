-- Prove2me | Theorems.hex_63.hex_c8.Thm_P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_Rw_contDiffOn__0925bc8903a7
-- name    : P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_Rw_contDiffOn__0925bc8903a7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:09:21.148538+00:00
-- url     : https://prove2.me/theorems/63c8679f-cc83-5d64-9bee-511b7be1f8a8
-- title:
--   P2 M Global Theory Companion Theory Sob GL Smooth Rw cont Diff On  0925bc8903a7: P2 M Global Theory Companion Theory Sob GL Smooth Rw cont Diff On  0925bc8903a7
-- statement:
--   The P2 M Global Theory Companion Theory Sob GL Smooth Rw cont Diff On  0925bc8903a7 construction uses the P2 M Global Theory Companion Theory Sob GL Smooth Rw cont Diff On  0925bc8903a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartAndRightWordsSmooth.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartAndRightWordsSmooth.lean#L34-L40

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

theorem P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_Rw_contDiffOn__0925bc8903a7 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) (w : List (Idx n)) :
    ContDiffOn ℝ ∞ (Rw w f) (GLs n) := by sorry

alias «GlobalTheory».«CompanionTheory».«SobGL».«Smooth».«Rw_contDiffOn'» := P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_Rw_contDiffOn__0925bc8903a7
