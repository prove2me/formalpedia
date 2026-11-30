-- Prove2me | Theorems.hex_a9.hex_e2.Thm_GlobalTheory_CompanionTheory_SobGL_Chart_hasFDerivAt_chart
-- name    : GlobalTheory.CompanionTheory.SobGL.Chart.hasFDerivAt_chart
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:19:33.004199+00:00
-- url     : https://prove2.me/theorems/a9e2eec8-d297-58d4-b04a-0875b4a6d79b
-- title:
--   Chart: has FDeriv At chart
-- statement:
--   The Chart construction uses the has FDeriv At chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartPartialEqRightWord.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartPartialEqRightWord.lean#L25-L30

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

theorem GlobalTheory.CompanionTheory.SobGL.Chart.hasFDerivAt_chart {n : ℕ} (t : Idx n → ℝ) :
    HasFDerivAt (fun t : Idx n → ℝ => (1 : Mat n) + cm t) (cmL n) t := by sorry
