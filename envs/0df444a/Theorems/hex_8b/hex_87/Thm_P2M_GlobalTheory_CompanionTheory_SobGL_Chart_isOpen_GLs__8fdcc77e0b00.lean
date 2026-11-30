-- Prove2me | Theorems.hex_8b.hex_87.Thm_P2M_GlobalTheory_CompanionTheory_SobGL_Chart_isOpen_GLs__8fdcc77e0b00
-- name    : P2M_GlobalTheory_CompanionTheory_SobGL_Chart_isOpen_GLs__8fdcc77e0b00
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:08.767356+00:00
-- url     : https://prove2.me/theorems/8b87c79e-3f9b-5a09-81f9-3ea3ec408bda
-- title:
--   P2 M Global Theory Companion Theory Sob GL Chart is Open GLs  8fdcc77e0b00: P2 M Global Theory Companion Theory Sob GL Chart is Open GLs  8fdcc77e0b00
-- statement:
--   The P2 M Global Theory Companion Theory Sob GL Chart is Open GLs  8fdcc77e0b00 construction uses the P2 M Global Theory Companion Theory Sob GL Chart is Open GLs  8fdcc77e0b00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartPartialEqRightWord.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartPartialEqRightWord.lean#L38-L40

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

theorem P2M_GlobalTheory_CompanionTheory_SobGL_Chart_isOpen_GLs__8fdcc77e0b00 {n : ℕ} : IsOpen (GLs n) := by sorry

alias «GlobalTheory».«CompanionTheory».«SobGL».«Chart».«isOpen_GLs'» := P2M_GlobalTheory_CompanionTheory_SobGL_Chart_isOpen_GLs__8fdcc77e0b00
