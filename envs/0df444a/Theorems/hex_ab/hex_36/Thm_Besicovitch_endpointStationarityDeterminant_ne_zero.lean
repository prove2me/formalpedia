-- Prove2me | Theorems.hex_ab.hex_36.Thm_Besicovitch_endpointStationarityDeterminant_ne_zero
-- name    : Besicovitch.endpointStationarityDeterminant_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:21:13.276415+00:00
-- url     : https://prove2.me/theorems/ab36a8a8-c6c0-411a-b1db-6ad06d548808
-- title:
--   Besicovitch: endpoint Stationarity Determinant ne zero
-- statement:
--   The endpoint stationarity system has nonzero determinant.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointWeights.lean#L851-L853
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointWeights.lean#L851-L853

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

theorem Besicovitch.endpointStationarityDeterminant_ne_zero :
    endpointStationarityDeterminant cStar certifiedEndpointPair.2 ≠ 0 := by sorry
