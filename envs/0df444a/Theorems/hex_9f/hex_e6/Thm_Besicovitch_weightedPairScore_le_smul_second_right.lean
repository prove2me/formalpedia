-- Prove2me | Theorems.hex_9f.hex_e6.Thm_Besicovitch_weightedPairScore_le_smul_second_right
-- name    : Besicovitch.weightedPairScore_le_smul_second_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:53:55.32496+00:00
-- url     : https://prove2.me/theorems/9fe6d94e-77aa-5a32-a77a-04d1167a2698
-- title:
--   Besicovitch: weighted Pair Score le smul second right
-- statement:
--   Moving the second child of the second pair inward cannot decrease the weighted score.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/WeightedReduction.lean#L126-L134
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/WeightedReduction.lean#L126-L134

module
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Mathlib.Topology.Order.IntermediateValue
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Besicovitch.weightedPairScore_le_smul_second_right (e : E) (c lambda mu : ℝ)
    (p₁ p₂ w₁ w₂ : E) {a : ℝ} (ha_zero : 0 ≤ a) (ha_one : a ≤ 1)
    (hmu : 0 ≤ mu) (hpenalty : 2 + mu ≤ weightedSecondPenalty c lambda mu) :
    weightedPairScore e c lambda mu p₁ p₂ w₁ w₂ ≤
      weightedPairScore e c lambda mu p₁ p₂ w₁ (a • w₂) := by sorry
