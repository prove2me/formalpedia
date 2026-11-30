-- Prove2me | Theorems.hex_81.hex_71.Thm_GlobalTheory_CompanionTheory_SobCube_line_bound
-- name    : GlobalTheory.CompanionTheory.SobCube.line_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:19:31.46113+00:00
-- url     : https://prove2.me/theorems/8171390e-b74a-5038-8256-027af129c554
-- title:
--   Sob Cube: line bound
-- statement:
--   The Sob Cube construction uses the line bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoincareValueBoundOnCube.lean#L204-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoincareValueBoundOnCube.lean#L204-L225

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

theorem GlobalTheory.CompanionTheory.SobCube.line_bound {ι V : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {ε : ℝ} (hε : 0 < ε) {U : Set (ι → ℝ)} {F : (ι → ℝ) → V}
    (hU : IsOpen U) (hKU : Set.Icc (0 : ι → ℝ) (fun _ => ε) ⊆ U) (hF : ContDiffOn ℝ ∞ F U)
    (L : List ι) (i : ι) (x : ι → ℝ) (hx : x ∈ Set.Icc (0 : ι → ℝ) (fun _ => ε)) (hxi : x i = 0) :
    ‖pd L F x‖ ^ 2 ≤ (2 / ε) * (∫ s in Set.Icc (0 : ℝ) ε, ‖pd L F (Function.update x i s)‖ ^ 2)
      + (2 * ε) * ∫ s in Set.Icc (0 : ℝ) ε, ‖pd (i :: L) F (Function.update x i s)‖ ^ 2 := by sorry
