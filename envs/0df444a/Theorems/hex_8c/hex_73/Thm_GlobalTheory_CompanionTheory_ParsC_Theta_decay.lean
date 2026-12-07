-- Prove2me | Theorems.hex_8c.hex_73.Thm_GlobalTheory_CompanionTheory_ParsC_Theta_decay
-- name    : GlobalTheory.CompanionTheory.ParsC.Theta.decay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:46.177657+00:00
-- url     : https://prove2.me/theorems/8c738f98-2dde-56d8-a7a8-160da027ecfc
-- title:
--   Theta: decay
-- statement:
--   The Theta construction uses the decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeColRight.lean#L58-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeColRight.lean#L58-L108

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeColRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.Theta

theorem GlobalTheory.CompanionTheory.ParsC.Theta.decay : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] (Ψ : SchwartzMap (M23 × V2) F) (N i : ℕ), ∃ K : ℝ, 0 ≤ K ∧ ∀ (κ : M22) (q : V2),
    ContDiff ℝ 2 (fun y : V2 => Ψ (col κ y, q)) ∧ ∀ l ≤ 2, ∀ y : V2,
      ‖iteratedFDeriv ℝ l (fun y : V2 => Ψ (col κ y, q)) y‖ ≤ K / ((1 + ‖κ‖) ^ N * (1 + ‖q‖) ^ i) * w5 y := by sorry
