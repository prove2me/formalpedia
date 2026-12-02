-- Prove2me | Theorems.hex_a2.hex_bb.Thm_Besicovitch_exists_norm_sub_smul_eq
-- name    : Besicovitch.exists_norm_sub_smul_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:53:41.924266+00:00
-- url     : https://prove2.me/theorems/a2bba7d8-6b95-55b0-9c57-be814f13b9c4
-- title:
--   Besicovitch: exists norm sub smul eq
-- statement:
--   Scaling a point inward reaches every intermediate distance from another point.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/WeightedReduction.lean#L51-L61
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/WeightedReduction.lean#L51-L61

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

theorem Besicovitch.exists_norm_sub_smul_eq {p q : E} {c : ℝ} (hp : ‖p‖ < c)
    (hpq : c ≤ ‖p - q‖) :
    ∃ a ∈ Icc (0 : ℝ) 1, ‖p - a • q‖ = c := by sorry
