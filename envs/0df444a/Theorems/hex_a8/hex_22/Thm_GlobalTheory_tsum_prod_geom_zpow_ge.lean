-- Prove2me | Theorems.hex_a8.hex_22.Thm_GlobalTheory_tsum_prod_geom_zpow_ge
-- name    : GlobalTheory.tsum_prod_geom_zpow_ge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:42:55.360847+00:00
-- url     : https://prove2.me/theorems/a822cf79-2df9-47b7-be65-a7d75378170c
-- title:
--   Global Theory: tsum prod geom zpow ge
-- statement:
--   The Global Theory construction uses the tsum prod geom zpow ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricSeriesMultiIndex.lean#L62-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricSeriesMultiIndex.lean#L62-L81

import Mathlib
import Definitions.hex_73.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricSeriesMultiIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section

theorem GlobalTheory.tsum_prod_geom_zpow_ge : ∀ {ι : Type} [Fintype ι] (a : ι → ℤ) (r : ι → ℂ), (∀ i, r i ≠ 0) → (∀ i, ‖r i‖ < 1) →
    Summable (fun k : ι → ℤ => ‖if (∀ i, a i ≤ k i) then ∏ i, r i ^ k i else 0‖) ∧
    ∑' k : ι → ℤ, (if (∀ i, a i ≤ k i) then ∏ i, r i ^ k i else 0) = ∏ i, r i ^ a i * (1 - r i)⁻¹ := by sorry
