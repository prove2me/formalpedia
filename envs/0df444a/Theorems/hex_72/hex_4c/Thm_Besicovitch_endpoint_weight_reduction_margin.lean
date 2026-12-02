-- Prove2me | Theorems.hex_72.hex_4c.Thm_Besicovitch_endpoint_weight_reduction_margin
-- name    : Besicovitch.endpoint_weight_reduction_margin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:21:06.00646+00:00
-- url     : https://prove2.me/theorems/724c54ab-9212-55f4-b029-192433245b74
-- title:
--   Besicovitch: endpoint weight reduction margin
-- statement:
--   The endpoint weights meet the non-strict hypothesis of radial chord reduction.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointWeights.lean#L885-L887
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointWeights.lean#L885-L887

module
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Definitions.hex_e3.hex_6b.Def_Besicovitch_SixPoint_EndpointWeights
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.endpoint_weight_reduction_margin :
    2 + endpointMu ≤ weightedSecondPenalty cStar endpointLambda endpointMu := by sorry
