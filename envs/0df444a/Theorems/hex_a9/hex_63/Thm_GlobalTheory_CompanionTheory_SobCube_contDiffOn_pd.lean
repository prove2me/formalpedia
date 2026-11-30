-- Prove2me | Theorems.hex_a9.hex_63.Thm_GlobalTheory_CompanionTheory_SobCube_contDiffOn_pd
-- name    : GlobalTheory.CompanionTheory.SobCube.contDiffOn_pd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:22:18.606727+00:00
-- url     : https://prove2.me/theorems/a963ddfb-eed7-5200-b66f-02f0af59c88a
-- title:
--   Sob Cube: cont Diff On pd
-- statement:
--   The Sob Cube construction uses the cont Diff On pd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoincareValueBoundOnCube.lean#L181-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoincareValueBoundOnCube.lean#L181-L189

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_e2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoincareValueBoundOnCube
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
open scoped ContDiff ENNReal
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobCube

theorem GlobalTheory.CompanionTheory.SobCube.contDiffOn_pd {ι V : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {U : Set (ι → ℝ)} {F : (ι → ℝ) → V} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (L : List ι) : ContDiffOn ℝ ∞ (pd L F) U := by sorry
