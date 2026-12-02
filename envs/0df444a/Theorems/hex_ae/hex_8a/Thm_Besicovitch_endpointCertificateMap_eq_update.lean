-- Prove2me | Theorems.hex_ae.hex_8a.Thm_Besicovitch_endpointCertificateMap_eq_update
-- name    : Besicovitch.endpointCertificateMap_eq_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:50.3099+00:00
-- url     : https://prove2.me/theorems/ae8a4e87-f889-5949-8724-9047ee8fdbac
-- title:
--   Besicovitch: endpoint Certificate Map eq update
-- statement:
--   The Besicovitch construction uses the endpoint Certificate Map eq update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L460-L468
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L460-L468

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

theorem Besicovitch.endpointCertificateMap_eq_update (x : EndpointCertificateSpace) :
    endpointCertificateMap x =
      x - endpointCertificatePreconditioner (endpointCertificateSystem x) := by sorry
