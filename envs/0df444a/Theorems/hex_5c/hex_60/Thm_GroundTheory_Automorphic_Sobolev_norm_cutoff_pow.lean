-- Prove2me | Theorems.hex_5c.hex_60.Thm_GroundTheory_Automorphic_Sobolev_norm_cutoff_pow
-- name    : GroundTheory.Automorphic.Sobolev.norm_cutoff_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:29:49.136314+00:00
-- url     : https://prove2.me/theorems/5c60fc15-ceea-4447-b7a6-9528ffa947f0
-- title:
--   Sobolev: norm cutoff pow
-- statement:
--   The Sobolev construction uses the norm cutoff pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L79-L81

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

theorem GroundTheory.Automorphic.Sobolev.norm_cutoff_pow {χ : EuclideanSpace ℝ (Fin n) → ℝ} (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (s : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖((χ x : ℂ)) ^ s‖ = χ x ^ s := by sorry
