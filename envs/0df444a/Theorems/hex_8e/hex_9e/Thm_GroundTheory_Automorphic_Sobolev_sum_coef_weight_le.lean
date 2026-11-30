-- Prove2me | Theorems.hex_8e.hex_9e.Thm_GroundTheory_Automorphic_Sobolev_sum_coef_weight_le
-- name    : GroundTheory.Automorphic.Sobolev.sum_coef_weight_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:39.891493+00:00
-- url     : https://prove2.me/theorems/8e9e620f-0628-439d-9e5b-d5c5a38b7ab5
-- title:
--   Sobolev: sum coef weight le
-- statement:
--   The Sobolev construction uses the sum coef weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L601-L636
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L601-L636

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

theorem GroundTheory.Automorphic.Sobolev.sum_coef_weight_le {k P d : ℕ} (hP1 : 1 ≤ P) (hdk : d + k ≤ P) {Ca Ma B L : ℝ}
    (hCa : 0 ≤ Ca) (hMa : 0 ≤ Ma) (hB0 : 0 ≤ B) (hL1 : 1 ≤ L) (hML : 2 * Ma ≤ L) (w : ℕ → ℝ)
    (hw : ∀ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
      w (d + ij.2) ≤ B * L ^ (d + ij.2) * ((d + ij.2 : ℕ) : ℝ) ^ (d + ij.2)) :
    ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1),
        (k.choose ij.1 : ℝ) * (Ca * Ma ^ ij.1 * ij.1.factorial) * w (d + ij.2) ≤
      2 * Ca * Ma * (B * L ^ (P - 1) * (P : ℝ) ^ P) := by sorry
