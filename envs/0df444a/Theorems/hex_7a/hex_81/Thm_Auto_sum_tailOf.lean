-- Prove2me | Theorems.hex_7a.hex_81.Thm_Auto_sum_tailOf
-- name    : Auto.sum_tailOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:20:37.026678+00:00
-- url     : https://prove2.me/theorems/7a819b87-0e13-5c65-9004-aae018754b0f
-- title:
--   Auto: sum tail Of
-- statement:
--   The Auto construction uses the sum tail Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1578-L1583
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L1578-L1583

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

theorem Auto.sum_tailOf (m : ℕ) (I : Finset (Fin (m + 1))) (f : Fin (m + 1) → ℕ) :
    ∑ i ∈ tailOf m I, f i.succ = ∑ i ∈ I.erase 0, f i := by sorry
