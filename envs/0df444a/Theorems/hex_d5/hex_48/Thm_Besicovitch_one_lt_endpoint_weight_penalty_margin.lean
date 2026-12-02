-- Prove2me | Theorems.hex_d5.hex_48.Thm_Besicovitch_one_lt_endpoint_weight_penalty_margin
-- name    : Besicovitch.one_lt_endpoint_weight_penalty_margin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:21:03.148586+00:00
-- url     : https://prove2.me/theorems/d5480c06-4934-5c0d-84e1-45ac2536b6e6
-- title:
--   Besicovitch: one lt endpoint weight penalty margin
-- statement:
--   Radial shrinkage gains more than one unit beyond both Lipschitz losses.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointWeights.lean#L876-L882
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointWeights.lean#L876-L882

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

theorem Besicovitch.one_lt_endpoint_weight_penalty_margin :
    1 < weightedSecondPenalty cStar endpointLambda endpointMu - (2 + endpointMu) := by sorry
