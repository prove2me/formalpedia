-- Prove2me | Theorems.hex_4b.hex_3e.Thm_Besicovitch_fourChildren_routing
-- name    : Besicovitch.fourChildren_routing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:54:45.129178+00:00
-- url     : https://prove2.me/theorems/4b3ef1c4-d233-520a-a63f-6f9e8712719d
-- title:
--   Besicovitch: four Children routing
-- statement:
--   Failure of every split forces a single, row, column, or matching routing term.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L410-L431
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FourChildren.lean#L410-L431

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]

theorem Besicovitch.fourChildren_routing {L M T B11 B12 B21 B22 : ℝ}
    (hL : L ≤ 2) (hM : M ≤ 2) (hsameL : 2 * L ≤ T) (hsameM : 2 * M ≤ T)
    (hfail : ∀ x y : ℝ, L - 1 ≤ x → x ≤ 1 → M - 1 ≤ y → y ≤ 1 →
      T < fourChildrenSplitDiameter L M x y B11 B12 B21 B22) :
    T < L + M + B11 - 2 ∨ T < L + M + B12 - 2 ∨
      T < L + M + B21 - 2 ∨ T < L + M + B22 - 2 ∨
      2 * T < L + M + L - 2 + B11 + B12 ∨
      2 * T < L + M + L - 2 + B21 + B22 ∨
      2 * T < L + M + M - 2 + B11 + B21 ∨
      2 * T < L + M + M - 2 + B12 + B22 ∨
      2 * T < L + M + B11 + B22 ∨ 2 * T < L + M + B12 + B21 := by sorry
