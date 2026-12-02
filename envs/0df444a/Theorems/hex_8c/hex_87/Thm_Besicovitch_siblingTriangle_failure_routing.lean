-- Prove2me | Theorems.hex_8c.hex_87.Thm_Besicovitch_siblingTriangle_failure_routing
-- name    : Besicovitch.siblingTriangle_failure_routing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:24.252358+00:00
-- url     : https://prove2.me/theorems/8c877677-95b3-5d71-8633-cc8ad5fdb01c
-- title:
--   Besicovitch: sibling Triangle failure routing
-- statement:
--   If every feasible split fails, an endpoint or balanced cross term exceeds the target.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L675-L690
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/SiblingTriangle.lean#L675-L690

module
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]

theorem Besicovitch.siblingTriangle_failure_routing
    {L M T : ℝ} {leftReach rightReach : SixPointLabel → ℝ}
    (hL : L ≤ 2) (hsameL : 2 * L ≤ T) (hsameM : 2 * M ≤ T)
    (hfail : ∀ x : ℝ, L - 1 ≤ x → x ≤ 1 →
      T < siblingTriangleSplitDiameter L M x leftReach rightReach) :
    (∃ label, T < L - 1 + leftReach label) ∨
      (∃ label, T < L - 1 + rightReach label) ∨
      ∃ leftLabel rightLabel,
        2 * T < L + leftReach leftLabel + rightReach rightLabel := by sorry
