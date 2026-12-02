-- Prove2me | Theorems.hex_7c.hex_42.Thm_Besicovitch_SixPointConfiguration_redRootEdgeInternalSlack_neg_of_matching_endpoint
-- name    : Besicovitch.SixPointConfiguration.redRootEdgeInternalSlack_neg_of_matching_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:28.542549+00:00
-- url     : https://prove2.me/theorems/7c42be37-321d-55b2-8047-07799ab02c14
-- title:
--   Six Point Configuration: red Root Edge Internal Slack neg of matching endpoint
-- statement:
--   In an admissible configuration, a diagonal matching and its red coincident endpoint rule out
--   the red root-edge internal primitive.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L1211-L1269
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RootEdge.lean#L1211-L1269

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

theorem Besicovitch.SixPointConfiguration.redRootEdgeInternalSlack_neg_of_matching_endpoint
    [InnerProductSpace ℝ E]
    (configuration : SixPointConfiguration E) (h : configuration.IsAdmissibleAt barS)
    (hmatching : 0 ≤ matchingFailureSlack barC
      (dist (configuration .red .left) (configuration .red .right))
      (dist (configuration .blue .left) (configuration .blue .right))
      (dist (configuration .red .left) (configuration .blue .left))
      (dist (configuration .red .right) (configuration .blue .right)))
    (hendpoint : 0 ≤ redEndpointFailureSlack barC
      (dist (configuration .red .left) (configuration .red .right))
      (dist (configuration .blue .left) (configuration .blue .right))
      (dist (configuration .blue .root) (configuration .blue .left))
      (dist (configuration .blue .root) (configuration .blue .right))
      (dist (configuration .red .left) (configuration .blue .left))) :
    redRootEdgeInternalSlack barC
      (dist (configuration .blue .left) (configuration .blue .right))
      (dist (configuration .red .root) (configuration .red .right))
      (dist (configuration .blue .root) (configuration .blue .left))
      (dist (configuration .blue .root) (configuration .blue .right)) < 0 := by sorry
