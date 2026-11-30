-- Prove2me | Theorems.hex_b9.hex_75.Thm_GroundTheory_Automorphic_Sobolev_sum_choose_weight_le
-- name    : GroundTheory.Automorphic.Sobolev.sum_choose_weight_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:51:32.951798+00:00
-- url     : https://prove2.me/theorems/b975983f-862f-4c86-a4b7-65bd36441384
-- title:
--   Sobolev: sum choose weight le
-- statement:
--   The Sobolev construction uses the sum choose weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L572-L599
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L572-L599

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.sum_choose_weight_le {j P k : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ antidiagonal j)
    {K B L : ℝ} (hK0 : 0 ≤ K) (hB0 : 0 ≤ B) (hL1 : 1 ≤ L) (hP1 : 1 ≤ P) (w : ℕ → ℝ)
    (hw : ∀ ij ∈ S, w (ij.2 + k) ≤ B * L ^ (ij.2 + k) * ((ij.2 + k : ℕ) : ℝ) ^ (ij.2 + k))
    (hidx : ∀ ij ∈ S, ij.2 + k + 1 ≤ P ∧ ij.2 + k + ij.1 ≤ P) :
    ∑ ij ∈ S, (j.choose ij.1 : ℝ) * (K * (P : ℝ) ^ ij.1) * w (ij.2 + k) ≤
      2 ^ j * K * (B * L ^ (P - 1) * (P : ℝ) ^ P) := by sorry
