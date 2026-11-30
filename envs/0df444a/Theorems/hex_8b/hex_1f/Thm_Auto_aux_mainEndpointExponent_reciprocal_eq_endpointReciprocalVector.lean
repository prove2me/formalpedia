-- Prove2me | Theorems.hex_8b.hex_1f.Thm_Auto_aux_mainEndpointExponent_reciprocal_eq_endpointReciprocalVector
-- name    : Auto.aux_mainEndpointExponent_reciprocal_eq_endpointReciprocalVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:38:58.575874+00:00
-- url     : https://prove2.me/theorems/8b1fe7e1-24b8-5830-b1c8-55a316977c6e
-- title:
--   Auto: aux main Endpoint Exponent reciprocal eq endpoint Reciprocal Vector
-- statement:
--   The reciprocal of `mainEndpointExponent` is its corresponding coordinate
--   of `endpointReciprocalVector`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2716-L2735
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2716-L2735

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_mainEndpointExponent_reciprocal_eq_endpointReciprocalVector
    {n : ℕ} (_hn : 2 ≤ n) (i : Fin n) :
    ((mainEndpointExponent n i)⁻¹).toReal = endpointReciprocalVector n i := by sorry
