-- Prove2me | Theorems.hex_5c.hex_e4.Thm_Besicovitch_rootEdge_internal_separator_lt
-- name    : Besicovitch.rootEdge_internal_separator_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:42.056598+00:00
-- url     : https://prove2.me/theorems/5ce4d920-963c-5f66-8290-130dacd9648a
-- title:
--   Besicovitch: root Edge internal separator lt
-- statement:
--   The internal root-edge slack has a strictly negative positive separator.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L1129-L1152
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L1129-L1152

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

theorem Besicovitch.rootEdge_internal_separator_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e p₁ p₂ w₁ w₂ : E) (he : ‖e‖ = 1)
    (hp₁ : ‖p₁‖ ≤ 1) (hp₂ : ‖p₂‖ ≤ 1) (hw₁ : ‖w₁‖ ≤ 1)
    (hw₂ : ‖w₂‖ ≤ 1)
    (hredSeparation : barC ≤ ‖p₁ - p₂‖)
    (hblueSeparation : barC ≤ ‖w₁ - w₂‖) :
    19 * matchingFailureSlack barC ‖p₁ - p₂‖ ‖w₁ - w₂‖
          ‖e - p₁ - w₁‖ ‖e - p₂ - w₂‖ +
        6 * redEndpointFailureSlack barC ‖p₁ - p₂‖ ‖w₁ - w₂‖
          ‖w₁‖ ‖w₂‖ ‖e - p₁ - w₁‖ +
        24 * redRootEdgeInternalSlack barC ‖w₁ - w₂‖ ‖p₂‖ ‖w₁‖ ‖w₂‖ <
      0 := by sorry
