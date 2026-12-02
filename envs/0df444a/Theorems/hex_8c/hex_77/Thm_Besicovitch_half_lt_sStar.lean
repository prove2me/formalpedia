-- Prove2me | Theorems.hex_8c.hex_77.Thm_Besicovitch_half_lt_sStar
-- name    : Besicovitch.half_lt_sStar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:11:37.503468+00:00
-- url     : https://prove2.me/theorems/8c77d0a0-568b-51aa-a5e3-8fbb3f359563
-- title:
--   Besicovitch: half lt s Star
-- statement:
--   The six-point endpoint is larger than one half.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L97-L98
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L97-L98

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.half_lt_sStar : 1 / 2 < sStar := by sorry
