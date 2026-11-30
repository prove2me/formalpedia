-- Prove2me | Theorems.hex_ac.hex_03.Thm_Auto_sum_endpointWeight_of_zero_mem
-- name    : Auto.sum_endpointWeight_of_zero_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:20:39.02626+00:00
-- url     : https://prove2.me/theorems/ac03809b-eee2-59f8-9991-7933c2095e91
-- title:
--   Auto: sum endpoint Weight of zero mem
-- statement:
--   The Auto construction uses the sum endpoint Weight of zero mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1618-L1624
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1618-L1624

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

theorem Auto.sum_endpointWeight_of_zero_mem (m : ℕ) (I : Finset (Fin (m + 2)))
    (h0 : 0 ∈ I) :
    ∑ i ∈ I, endpointWeight (m + 2) i =
      2 ^ (m + 1) + ∑ i ∈ tailOf (m + 1) I, endpointWeight (m + 1) i := by sorry
