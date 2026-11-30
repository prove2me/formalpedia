-- Prove2me | Theorems.hex_9d.hex_54.Thm_GlobalTheory_CompanionTheory_SobGL_Chart_cmL_apply
-- name    : GlobalTheory.CompanionTheory.SobGL.Chart.cmL_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:04:52.403811+00:00
-- url     : https://prove2.me/theorems/9d54d1a4-1e88-5620-ac62-c8a884e9a5ad
-- title:
--   Chart: cm L apply
-- statement:
--   The Chart construction uses the cm L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartPartialEqRightWord.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartPartialEqRightWord.lean#L18-L19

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

theorem GlobalTheory.CompanionTheory.SobGL.Chart.cmL_apply {n : ℕ} (t : Idx n → ℝ) : cmL n t = cm t := by sorry
