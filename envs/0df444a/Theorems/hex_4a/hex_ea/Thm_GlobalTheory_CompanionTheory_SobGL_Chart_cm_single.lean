-- Prove2me | Theorems.hex_4a.hex_ea.Thm_GlobalTheory_CompanionTheory_SobGL_Chart_cm_single
-- name    : GlobalTheory.CompanionTheory.SobGL.Chart.cm_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:19:31.265219+00:00
-- url     : https://prove2.me/theorems/4aeab5a4-1174-5209-aa96-0f8cda209ffc
-- title:
--   Chart: cm single
-- statement:
--   The Chart construction uses the cm single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartPartialEqRightWord.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartPartialEqRightWord.lean#L21-L23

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

theorem GlobalTheory.CompanionTheory.SobGL.Chart.cm_single {n : ℕ} (p : Idx n) : cmL n (Pi.single p 1) = bs p := by sorry
