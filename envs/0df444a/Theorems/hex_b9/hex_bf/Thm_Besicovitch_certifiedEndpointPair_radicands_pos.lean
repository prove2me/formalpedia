-- Prove2me | Theorems.hex_b9.hex_bf.Thm_Besicovitch_certifiedEndpointPair_radicands_pos
-- name    : Besicovitch.certifiedEndpointPair_radicands_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:14:27.101938+00:00
-- url     : https://prove2.me/theorems/b9bf773f-7236-5daf-bc53-d9c7d7039a50
-- title:
--   Besicovitch: certified Endpoint Pair radicands pos
-- statement:
--   The certified endpoint radicands are strictly positive.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L60-L65
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L60-L65

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.certifiedEndpointPair_radicands_pos :
    0 < (certifiedEndpointPair.2 ^ 2 - 1) / 2 ∧
      0 < (certifiedEndpointPair.2 ^ 2 +
        (4 * certifiedEndpointPair.1 ^ 2 - 2 * certifiedEndpointPair.1 -
          certifiedEndpointPair.2) ^ 2) / 2 - certifiedEndpointPair.1 ^ 2 := by sorry
