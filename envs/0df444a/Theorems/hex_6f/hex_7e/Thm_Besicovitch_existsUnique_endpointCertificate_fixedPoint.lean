-- Prove2me | Theorems.hex_6f.hex_7e.Thm_Besicovitch_existsUnique_endpointCertificate_fixedPoint
-- name    : Besicovitch.existsUnique_endpointCertificate_fixedPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:06:33.978948+00:00
-- url     : https://prove2.me/theorems/6f7ecfe6-6500-5e96-bef2-7b448b7f4376
-- title:
--   Besicovitch: exists Unique endpoint Certificate fixed Point
-- statement:
--   The exact contraction certificate isolates a unique normalized fixed point.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L487-L492
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L487-L492

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch

theorem Besicovitch.existsUnique_endpointCertificate_fixedPoint :
    ∃! x, x ∈ endpointCertificateBox ∧ IsFixedPt endpointCertificateMap x := by sorry
