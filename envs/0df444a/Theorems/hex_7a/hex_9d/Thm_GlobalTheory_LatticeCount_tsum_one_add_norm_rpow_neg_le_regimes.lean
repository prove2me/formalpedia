-- Prove2me | Theorems.hex_7a.hex_9d.Thm_GlobalTheory_LatticeCount_tsum_one_add_norm_rpow_neg_le_regimes
-- name    : GlobalTheory.LatticeCount.tsum_one_add_norm_rpow_neg_le_regimes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:05:47.90703+00:00
-- url     : https://prove2.me/theorems/7a9d9402-b94e-4cef-bac5-b4fcfb84e616
-- title:
--   Lattice Count: tsum one add norm rpow neg le regimes
-- statement:
--   The Lattice Count construction uses the tsum one add norm rpow neg le regimes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumOneAddNormRpowNegLeEuclidean.lean#L167-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumOneAddNormRpowNegLeEuclidean.lean#L167-L196

import Mathlib
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumOneAddNormRpowNegLeEuclidean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Module
open scoped ENNReal
open GlobalTheory GlobalTheory.LatticeCount
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.LatticeCount.tsum_one_add_norm_rpow_neg_le_regimes (hD : 1 ≤ finrank ℝ V) {M : ℝ}
    (hM : (finrank ℝ V : ℝ) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ : AddSubgroup V) (r : ℝ), 0 < r → (∀ x ∈ Λ, x ≠ 0 → r ≤ ‖x‖) →
      Summable (fun x : ((Λ : Set V) \ {0} : Set V) => (1 + ‖(x : V)‖) ^ (-M)) ∧
      (r ≤ 1 → ∑' x : ((Λ : Set V) \ {0} : Set V), (1 + ‖(x : V)‖) ^ (-M) ≤
        C * r ^ (-(finrank ℝ V : ℝ))) ∧
      (1 ≤ r → ∑' x : ((Λ : Set V) \ {0} : Set V), (1 + ‖(x : V)‖) ^ (-M) ≤
        C * r ^ ((finrank ℝ V : ℝ) - M)) := by sorry
