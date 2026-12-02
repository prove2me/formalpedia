-- Prove2me | Theorems.hex_8d.hex_00.Thm_Besicovitch_endpointLambda_mem_interval
-- name    : Besicovitch.endpointLambda_mem_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:21:01.321584+00:00
-- url     : https://prove2.me/theorems/8d00276a-c3cd-5368-bc62-560c677cc267
-- title:
--   Besicovitch: endpoint Lambda mem interval
-- statement:
--   The first endpoint weight lies between `0.08` and `0.1`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointWeights.lean#L833-L835
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointWeights.lean#L833-L835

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

theorem Besicovitch.endpointLambda_mem_interval :
    (2 : ℝ) / 25 ≤ endpointLambda ∧ endpointLambda ≤ 1 / 10 := by sorry
