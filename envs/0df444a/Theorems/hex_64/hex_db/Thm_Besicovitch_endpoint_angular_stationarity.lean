-- Prove2me | Theorems.hex_64.hex_db.Thm_Besicovitch_endpoint_angular_stationarity
-- name    : Besicovitch.endpoint_angular_stationarity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:21:01.33963+00:00
-- url     : https://prove2.me/theorems/64db7ed3-58c5-5ef5-87b5-0033e6b33555
-- title:
--   Besicovitch: endpoint angular stationarity
-- statement:
--   Cramer's endpoint weights satisfy angular stationarity exactly.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointWeights.lean#L856-L863
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointWeights.lean#L856-L863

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

theorem Besicovitch.endpoint_angular_stationarity :
    endpointBaseAngularCoefficient cStar certifiedEndpointPair.2 +
        endpointLambda * endpointLambdaAngularCoefficient certifiedEndpointPair.2 +
      endpointMu * endpointMuAngularCoefficient cStar certifiedEndpointPair.2 = 0 := by sorry
