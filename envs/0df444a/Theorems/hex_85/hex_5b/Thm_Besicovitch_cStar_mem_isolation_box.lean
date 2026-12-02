-- Prove2me | Theorems.hex_85.hex_5b.Thm_Besicovitch_cStar_mem_isolation_box
-- name    : Besicovitch.cStar_mem_isolation_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:11:42.143067+00:00
-- url     : https://prove2.me/theorems/855b25ee-25d3-570b-b0d9-c1b7b3380bdf
-- title:
--   Besicovitch: c Star mem isolation box
-- statement:
--   `cStar` lies strictly inside the certified rational isolation interval.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L74-L78
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L74-L78

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.cStar_mem_isolation_box :
    13866128436518096 / 10 ^ 16 < cStar ∧
      cStar < 13866128436518100 / 10 ^ 16 := by sorry
