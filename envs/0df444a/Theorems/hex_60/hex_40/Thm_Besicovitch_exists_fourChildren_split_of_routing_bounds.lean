-- Prove2me | Theorems.hex_60.hex_40.Thm_Besicovitch_exists_fourChildren_split_of_routing_bounds
-- name    : Besicovitch.exists_fourChildren_split_of_routing_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:54:42.247582+00:00
-- url     : https://prove2.me/theorems/60401d1b-5766-5b99-aaab-871800c890e4
-- title:
--   Besicovitch: exists four Children split of routing bounds
-- statement:
--   The routing bounds give a split whose four cross terms are all below the target.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L318-L378
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L318-L378

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]

theorem Besicovitch.exists_fourChildren_split_of_routing_bounds
    {L M T B11 B12 B21 B22 : ℝ} (hL : L ≤ 2) (hM : M ≤ 2)
    (h11 : L + M + B11 - 2 ≤ T) (h12 : L + M + B12 - 2 ≤ T)
    (h21 : L + M + B21 - 2 ≤ T) (h22 : L + M + B22 - 2 ≤ T)
    (hrow1 : L + M + L - 2 + B11 + B12 ≤ 2 * T)
    (hrow2 : L + M + L - 2 + B21 + B22 ≤ 2 * T)
    (hcolumn1 : L + M + M - 2 + B11 + B21 ≤ 2 * T)
    (hcolumn2 : L + M + M - 2 + B12 + B22 ≤ 2 * T)
    (hmatching1 : L + M + B11 + B22 ≤ 2 * T)
    (hmatching2 : L + M + B12 + B21 ≤ 2 * T) :
    ∃ x y : ℝ, L - 1 ≤ x ∧ x ≤ 1 ∧ M - 1 ≤ y ∧ y ≤ 1 ∧
      B11 + x + y ≤ T ∧ B12 + x + (M - y) ≤ T ∧
      B21 + (L - x) + y ≤ T ∧ B22 + (L - x) + (M - y) ≤ T := by sorry
