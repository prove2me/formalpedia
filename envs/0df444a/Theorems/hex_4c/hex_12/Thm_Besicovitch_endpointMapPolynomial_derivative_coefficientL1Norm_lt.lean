-- Prove2me | Theorems.hex_4c.hex_12.Thm_Besicovitch_endpointMapPolynomial_derivative_coefficientL1Norm_lt
-- name    : Besicovitch.endpointMapPolynomial_derivative_coefficientL1Norm_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:22.423149+00:00
-- url     : https://prove2.me/theorems/4c127dad-70c0-5a00-a264-f33608ed44fc
-- title:
--   Besicovitch: endpoint Map Polynomial derivative coefficient L1 Norm lt
-- statement:
--   The exact derivative certificate makes the fixed-point map a strict contraction.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L94-L109
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean#L94-L109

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
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem Besicovitch.endpointMapPolynomial_derivative_coefficientL1Norm_lt (i : Fin 2) :
    DenseBivariatePolynomial.coefficientL1Norm
        (DenseBivariatePolynomial.derivFirst (DenseEndpoint.fixedMap i)) +
      DenseBivariatePolynomial.coefficientL1Norm
        (DenseBivariatePolynomial.derivSecond (DenseEndpoint.fixedMap i)) <
      1 / 10 ^ 9 := by sorry
