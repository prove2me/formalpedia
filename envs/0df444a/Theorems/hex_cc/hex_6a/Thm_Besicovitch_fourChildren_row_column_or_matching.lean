-- Prove2me | Theorems.hex_cc.hex_6a.Thm_Besicovitch_fourChildren_row_column_or_matching
-- name    : Besicovitch.fourChildren_row_column_or_matching
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:56:11.937257+00:00
-- url     : https://prove2.me/theorems/cc6a7bd6-9660-5b52-9c5b-84f484333bb1
-- title:
--   Besicovitch: four Children row column or matching
-- statement:
--   In the endpoint range, four-child failure routes to a row, column, or matching.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L434-L475
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L434-L475

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]

theorem Besicovitch.fourChildren_row_column_or_matching
    {c L M B11 B12 B21 B22 : ℝ} (hc_one : 1 < c) (hc_two : c ≤ 2)
    (hcL : c ≤ L) (hcM : c ≤ M) (hL : L ≤ 2) (hM : M ≤ 2)
    (hsame_gap : 0 < c * (c + 2) - 4) (hsingle_gap : 1 < 2 * c * (c - 1))
    (hB11 : B11 ≤ 3) (hB12 : B12 ≤ 3) (hB21 : B21 ≤ 3) (hB22 : B22 ≤ 3)
    (hfail : ∀ x y : ℝ, L - 1 ≤ x → x ≤ 1 → M - 1 ≤ y → y ≤ 1 →
      c * (L + M) < fourChildrenSplitDiameter L M x y B11 B12 B21 B22) :
    2 + 2 * (c - 1) * L + (2 * c - 1) * M ≤ B11 + B12 ∨
      2 + 2 * (c - 1) * L + (2 * c - 1) * M ≤ B21 + B22 ∨
      2 + (2 * c - 1) * L + 2 * (c - 1) * M ≤ B11 + B21 ∨
      2 + (2 * c - 1) * L + 2 * (c - 1) * M ≤ B12 + B22 ∨
      (2 * c - 1) * (L + M) ≤ B11 + B22 ∨
      (2 * c - 1) * (L + M) ≤ B12 + B21 := by sorry
