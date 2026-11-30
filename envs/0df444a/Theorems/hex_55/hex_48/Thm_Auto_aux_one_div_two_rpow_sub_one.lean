-- Prove2me | Theorems.hex_55.hex_48.Thm_Auto_aux_one_div_two_rpow_sub_one
-- name    : Auto.aux_one_div_two_rpow_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T02:23:40.205351+00:00
-- url     : https://prove2.me/theorems/554835cf-6001-570d-a077-50033f573371
-- title:
--   Auto: aux one div two rpow sub one
-- statement:
--   The Auto construction uses the aux one div two rpow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5864-L5868
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5864-L5868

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

theorem Auto.aux_one_div_two_rpow_sub_one (n : ℕ) :
    1 / (2 : ℝ) ^ ((n : ℝ) - 1) = (2 : ℝ) ^ (1 - (n : ℝ)) := by sorry
