-- Prove2me | Theorems.hex_85.hex_31.Thm_GroundTheory_Automorphic_Sobolev_sum_filter_antidiagonal_pow_le
-- name    : GroundTheory.Automorphic.Sobolev.sum_filter_antidiagonal_pow_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:03.436963+00:00
-- url     : https://prove2.me/theorems/8531c21d-7cdf-466a-ad2e-5a16fdf68df7
-- title:
--   Sobolev: sum filter antidiagonal pow le
-- statement:
--   The Sobolev construction uses the sum filter antidiagonal pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L61-L73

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

theorem GroundTheory.Automorphic.Sobolev.sum_filter_antidiagonal_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (k : ℕ) :
    ∑ ij ∈ (antidiagonal k).filter (fun ij ↦ 0 < ij.1), r ^ ij.1 ≤ 2 * r := by sorry
