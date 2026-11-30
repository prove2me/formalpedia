-- Prove2me | Theorems.hex_81.hex_38.Thm_GroundTheory_Automorphic_Sobolev_exists_norm_iteratedFDeriv_pow_le
-- name    : GroundTheory.Automorphic.Sobolev.exists_norm_iteratedFDeriv_pow_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:51:09.678796+00:00
-- url     : https://prove2.me/theorems/8138585d-b7af-5bf8-8307-ebf6f7558f5d
-- title:
--   Sobolev: exists norm iterated FDeriv pow le
-- statement:
--   The Sobolev construction uses the exists norm iterated FDeriv pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L151-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCutoff.lean#L151-L201

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.exists_norm_iteratedFDeriv_pow_le {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (L : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ L → i ≤ s →
      ‖iteratedFDeriv ℝ i (fun y ↦ ((χ y : ℂ)) ^ s) x‖ ≤ K * (s : ℝ) ^ i * χ x ^ (s - i) := by sorry
