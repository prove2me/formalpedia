-- Prove2me | Theorems.hex_58.hex_66.Thm_Auto_lower_endpointWeight
-- name    : Auto.lower_endpointWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:20:49.534241+00:00
-- url     : https://prove2.me/theorems/58660c99-2112-530f-b162-efe0fe59e1c2
-- title:
--   Auto: lower endpoint Weight
-- statement:
--   The Auto construction uses the lower endpoint Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1630-L1688
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1630-L1688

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

theorem Auto.lower_endpointWeight : ∀ m : ℕ, 1 ≤ m →
    ∀ I : Finset (Fin m), I.Nonempty →
      2 ^ I.card ≤ ∑ i ∈ I, endpointWeight m i
  := by sorry
