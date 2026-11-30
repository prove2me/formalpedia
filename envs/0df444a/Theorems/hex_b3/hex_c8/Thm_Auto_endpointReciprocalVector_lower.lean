-- Prove2me | Theorems.hex_b3.hex_c8.Thm_Auto_endpointReciprocalVector_lower
-- name    : Auto.endpointReciprocalVector_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:21:54.903143+00:00
-- url     : https://prove2.me/theorems/b3c865b1-e6b6-4779-bc9f-fd733bdf3cae
-- title:
--   Auto: endpoint Reciprocal Vector lower
-- statement:
--   The Auto construction uses the endpoint Reciprocal Vector lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1742-L1749
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1742-L1749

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

theorem Auto.endpointReciprocalVector_lower (m : ℕ) (hm : 1 ≤ m)
    (I : Finset (Fin m)) (hI : I.Nonempty) :
    (2 : ℝ) ^ I.card / (2 : ℝ) ^ (m + 1) ≤
      ∑ i ∈ I, endpointReciprocalVector m i := by sorry
