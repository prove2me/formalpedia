-- Prove2me | Theorems.hex_82.hex_93.Thm_Besicovitch_DenseEndpoint_eval_scaledS
-- name    : Besicovitch.DenseEndpoint.eval_scaledS
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:54.2068+00:00
-- url     : https://prove2.me/theorems/82938833-1c97-53e5-a510-ef25e5ebc0f9
-- title:
--   Dense Endpoint: eval scaled S
-- statement:
--   The Dense Endpoint construction uses the eval scaled S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L154-L159
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L154-L159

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

theorem Besicovitch.DenseEndpoint.eval_scaledS (u : EndpointCertificateSpace) :
    DenseBivariatePolynomial.eval DenseEndpoint.scaledS (u 0) (u 1) =
      endpointCertificateS u := by sorry
