-- Prove2me | Theorems.hex_d6.hex_68.Thm_P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_continuous_cm__9e27049b0f02
-- name    : P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_continuous_cm__9e27049b0f02
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:11:54.825335+00:00
-- url     : https://prove2.me/theorems/d668c949-ec79-58c0-99bf-100286ef4173
-- title:
--   P2 M Global Theory Companion Theory Sob GL Smooth continuous cm  9e27049b0f02: P2 M Global Theory Companion Theory Sob GL Smooth continuous cm  9e27049b0f02
-- statement:
--   The P2 M Global Theory Companion Theory Sob GL Smooth continuous cm  9e27049b0f02 construction uses the P2 M Global Theory Companion Theory Sob GL Smooth continuous cm  9e27049b0f02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartAndRightWordsSmooth.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartAndRightWordsSmooth.lean#L17-L19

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

theorem P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_continuous_cm__9e27049b0f02 (n : ℕ) : Continuous (cm (n := n)) := by sorry

alias «GlobalTheory».«CompanionTheory».«SobGL».«Smooth».«continuous_cm'» := P2M_GlobalTheory_CompanionTheory_SobGL_Smooth_continuous_cm__9e27049b0f02
