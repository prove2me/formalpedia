-- Prove2me | Theorems.hex_4c.hex_5a.Thm_GlobalTheory_CompanionTheory_SobGL_lg_eq_log_lgArg
-- name    : GlobalTheory.CompanionTheory.SobGL.lg_eq_log_lgArg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:20:08.529813+00:00
-- url     : https://prove2.me/theorems/4c5a3e63-67c2-5a8a-aab9-4c497495ea81
-- title:
--   Sob GL: lg eq log lg Arg
-- statement:
--   The Sob GL construction uses the lg eq log lg Arg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthContinuousProperSublevel.lean#L42-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthContinuousProperSublevel.lean#L42-L42

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL

theorem GlobalTheory.CompanionTheory.SobGL.lg_eq_log_lgArg {n : ℕ} (y : Mat n) : lg y = Real.log (lgArg (y, y⁻¹)) := by sorry
