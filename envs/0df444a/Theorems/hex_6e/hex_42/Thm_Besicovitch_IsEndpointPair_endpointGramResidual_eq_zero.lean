-- Prove2me | Theorems.hex_6e.hex_42.Thm_Besicovitch_IsEndpointPair_endpointGramResidual_eq_zero
-- name    : Besicovitch.IsEndpointPair.endpointGramResidual_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:55:49.636003+00:00
-- url     : https://prove2.me/theorems/6e427db6-9f42-58b0-ade6-24455a5fae14
-- title:
--   Is Endpoint Pair: endpoint Gram Residual eq zero
-- statement:
--   The Gram equation says exactly that its residual vanishes.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L119-L123
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L119-L123

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.IsEndpointPair.endpointGramResidual_eq_zero {c B : ℝ}
    (h : IsEndpointPair c B) : endpointGramResidual c B = 0 := by sorry
