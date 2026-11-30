-- Prove2me | Theorems.hex_6d.hex_38.Thm_GlobalTheory_ProdNormSum_integral_inv_one_add_norm_pow_le
-- name    : GlobalTheory.ProdNormSum.integral_inv_one_add_norm_pow_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:45.6861+00:00
-- url     : https://prove2.me/theorems/6d385b79-348b-47be-a06d-c711ef3c3943
-- title:
--   Prod Norm Sum: integral inv one add norm pow le
-- statement:
--   The Prod Norm Sum construction uses the integral inv one add norm pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeSumProdNormLeOfProdNormLowerBound.lean#L48-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeSumProdNormLeOfProdNormLowerBound.lean#L48-L100

import Mathlib
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Finset Filter Topology
open GlobalTheory GlobalTheory.ProdNormSum

theorem GlobalTheory.ProdNormSum.integral_inv_one_add_norm_pow_le (n : ℕ) (hn : 1 ≤ n) :
    Integrable (fun x : EuclideanSpace ℂ (Fin n) => ((1 + ‖x‖) ^ (2 * n + 4))⁻¹) ∧
      ∫ x : EuclideanSpace ℂ (Fin n), ((1 + ‖x‖) ^ (2 * n + 4))⁻¹ ≤
        ((n : ℝ) / 2 * 4 ^ n) * (volume : Measure (EuclideanSpace ℂ (Fin n))).real (ball 0 (1 / 2)) := by sorry
