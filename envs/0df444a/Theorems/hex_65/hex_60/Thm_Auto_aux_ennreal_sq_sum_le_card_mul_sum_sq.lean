-- Prove2me | Theorems.hex_65.hex_60.Thm_Auto_aux_ennreal_sq_sum_le_card_mul_sum_sq
-- name    : Auto.aux_ennreal_sq_sum_le_card_mul_sum_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:23:18.397927+00:00
-- url     : https://prove2.me/theorems/65604580-fd98-5212-aec4-b746efd9bd38
-- title:
--   Auto: aux ennreal sq sum le card mul sum sq
-- statement:
--   A finite Cauchy--Schwarz estimate for non-infinite extended nonnegative reals.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2510-L2524
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2510-L2524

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

theorem Auto.aux_ennreal_sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι]
    (a : ι → ℝ≥0∞) (ha : ∀ i, a i ≠ ∞) :
    (∑ i, a i) ^ 2 ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i, a i ^ 2 := by sorry
