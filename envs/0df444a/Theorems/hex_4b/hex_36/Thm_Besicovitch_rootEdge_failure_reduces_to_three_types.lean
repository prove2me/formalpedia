-- Prove2me | Theorems.hex_4b.hex_36.Thm_Besicovitch_rootEdge_failure_reduces_to_three_types
-- name    : Besicovitch.rootEdge_failure_reduces_to_three_types
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:19.744306+00:00
-- url     : https://prove2.me/theorems/4b362567-4ce6-5319-9425-060dce9872af
-- title:
--   Besicovitch: root Edge failure reduces to three types
-- statement:
--   The sixteen root-edge terms reduce pointwise to internal, `(1,1)`, or `(1,2)`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L105-L143
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L105-L143

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]

theorem Besicovitch.rootEdge_failure_reduces_to_three_types {R M T : ℝ}
    {rootReach childReach : SixPointLabel → ℝ} (hR : 0 < R)
    (hrootRoot : rootReach .root ≤ T - R) (hchildRoot : childReach .root ≤ T - R)
    (hleftLower : T - R ≤ rootReach .left)
    (hleftLargest : rootReach .right < rootReach .left)
    (hclose : ∀ label, label ≠ .root → rootReach label - R ≤ childReach label)
    (hroute : T < 2 * M ∨ (∃ label, T < rootReach label) ∨
      (∃ label, T < childReach label) ∨
      ∃ rootLabel childLabel,
        2 * T < R + rootReach rootLabel + childReach childLabel) :
    T < 2 * M ∨ 2 * T < R + rootReach .left + childReach .left ∨
      2 * T < R + rootReach .left + childReach .right := by sorry
