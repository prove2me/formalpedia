-- Prove2me | Theorems.hex_5a.hex_82.Thm_GlobalTheory_CompanionTheory_SobGL_pairOf_isInducing
-- name    : GlobalTheory.CompanionTheory.SobGL.pairOf_isInducing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:20:17.195355+00:00
-- url     : https://prove2.me/theorems/5a8277d2-4a7f-5be0-b164-6c12c1947dc2
-- title:
--   Sob GL: pair Of is Inducing
-- statement:
--   The Sob GL construction uses the pair Of is Inducing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthContinuousProperSublevel.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthContinuousProperSublevel.lean#L62-L66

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

theorem GlobalTheory.CompanionTheory.SobGL.pairOf_isInducing {n : ℕ} : Topology.IsInducing (pairOf (n := n)) := by sorry
