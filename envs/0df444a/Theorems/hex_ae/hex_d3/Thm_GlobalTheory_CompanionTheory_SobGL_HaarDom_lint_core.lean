-- Prove2me | Theorems.hex_ae.hex_d3.Thm_GlobalTheory_CompanionTheory_SobGL_HaarDom_lint_core
-- name    : GlobalTheory.CompanionTheory.SobGL.HaarDom.lint_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:20:14.595473+00:00
-- url     : https://prove2.me/theorems/aed35007-1920-52b9-9600-2e0b951140f5
-- title:
--   Haar Dom: lint core
-- statement:
--   The Haar Dom construction uses the lint core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarChartIntegralComparison.lean#L92-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarChartIntegralComparison.lean#L92-L119

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_77.hex_83.Def_GroundTheory_AutomorphicForms_RealGroupsHaar
import Definitions.hex_c4.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarChartIntegralComparison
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.HaarDom
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open scoped GroundTheory.Automorphic ENNReal

theorem GlobalTheory.CompanionTheory.SobGL.HaarDom.lint_core {n : ℕ} (g : Mat n → ℝ≥0∞) (Q : Set (Idx n → ℝ)) (S : Set (G n)) (hS : IsCompact S)
    (h : ∀ t ∈ Q, ∃ y ∈ S, y.val = 1 + cm t) (B : ℝ) (hB0 : 0 < B)
    (hB : ∀ y ∈ S, (‖(y : Mat n).det‖ ^ 2) ^ n ≤ B) :
    ∫⁻ t in Q, g (1 + cm t) ≤
      ENNReal.ofReal B * ∫⁻ y in S, g y.val ∂(GroundTheory.Automorphic.haarGLComplex (mu0 n)) := by sorry
