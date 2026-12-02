-- Prove2me | Theorems.hex_cc.hex_3f.Thm_Besicovitch_sStar_mem_isolation_box
-- name    : Besicovitch.sStar_mem_isolation_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:11:42.14265+00:00
-- url     : https://prove2.me/theorems/cc3f780e-c49d-5507-b52c-06a95d1b69a0
-- title:
--   Besicovitch: s Star mem isolation box
-- statement:
--   `sStar` lies strictly inside the half-coordinate isolation interval.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L81-L86
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L81-L86

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.sStar_mem_isolation_box :
    6933064218259048 / 10 ^ 16 < sStar ∧
      sStar < 6933064218259050 / 10 ^ 16 := by sorry
