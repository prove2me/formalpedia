-- Prove2me | Theorems.hex_db.hex_55.Thm_Auto_aux_endpointExponent_eq_of_reciprocal
-- name    : Auto.aux_endpointExponent_eq_of_reciprocal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:12.441104+00:00
-- url     : https://prove2.me/theorems/db55e6dd-0b2a-5205-8b50-4c3f7ce9e315
-- title:
--   Auto: aux endpoint Exponent eq of reciprocal
-- statement:
--   The Auto construction uses the aux endpoint Exponent eq of reciprocal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4857-L4880
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4857-L4880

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

theorem Auto.aux_endpointExponent_eq_of_reciprocal
    {m : ℕ}
    (hreciprocal : ∀ i : Fin (m + 1),
      ((mainEndpointExponent (m + 1) i)⁻¹).toReal =
        endpointReciprocalVector (m + 1) i)
    (π : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    Auto.multilinearExponentOfReciprocal
        (fun j ↦ endpointReciprocalVector (m + 1) (π j)) i =
      mainEndpointExponent (m + 1) (π i) := by sorry
