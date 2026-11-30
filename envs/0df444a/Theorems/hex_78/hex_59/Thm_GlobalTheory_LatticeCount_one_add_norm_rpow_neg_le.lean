-- Prove2me | Theorems.hex_78.hex_59.Thm_GlobalTheory_LatticeCount_one_add_norm_rpow_neg_le
-- name    : GlobalTheory.LatticeCount.one_add_norm_rpow_neg_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:54:26.571124+00:00
-- url     : https://prove2.me/theorems/7859402a-16a1-58ec-b71a-d1bc05e15de7
-- title:
--   Lattice Count: one add norm rpow neg le
-- statement:
--   The Lattice Count construction uses the one add norm rpow neg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumOneAddNormRpowNegLeEuclidean.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumOneAddNormRpowNegLeEuclidean.lean#L10-L23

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

theorem GlobalTheory.LatticeCount.one_add_norm_rpow_neg_le {s r : ℝ} (hs : 0 ≤ s) {x y : V} (hx : r ≤ ‖x‖)
    (hy : y ∈ ball x (r / 2)) :
    (1 + ‖x‖) ^ (-s) ≤ 2 ^ s * (1 + ‖y‖) ^ (-s) := by sorry
