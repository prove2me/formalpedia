-- Prove2me | Theorems.hex_53.hex_9f.Thm_Besicovitch_rootEdge_internal_expanded_lt
-- name    : Besicovitch.rootEdge_internal_expanded_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:42.146148+00:00
-- url     : https://prove2.me/theorems/539fe527-f938-5935-b43a-b19a55260fa7
-- title:
--   Besicovitch: root Edge internal expanded lt
-- statement:
--   The exact two-point tangent certificate for the root-edge internal separator.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L1093-L1106
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L1093-L1106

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

theorem Besicovitch.rootEdge_internal_expanded_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e p₁ p₂ w₁ w₂ : E) (he : ‖e‖ = 1)
    (hp₁ : ‖p₁‖ ≤ 1) (hp₂ : ‖p₂‖ ≤ 1) (hw₁ : ‖w₁‖ ≤ 1)
    (hw₂ : ‖w₂‖ ≤ 1)
    (hredSeparation : barC ≤ ‖p₁ - p₂‖)
    (hblueSeparation : barC ≤ ‖w₁ - w₂‖) :
    25 * ‖e - p₁ - w₁‖ + 19 * ‖e - p₂ - w₂‖ +
        (3 - 15 * barC) * ‖w₁‖ - (15 * barC + 3) * ‖w₂‖ -
        24 * barC * ‖p₂‖ + 95 * barC - 97 * barC ^ 2 - 6 < 0 := by sorry
