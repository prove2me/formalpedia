-- Prove2me | Theorems.hex_bc.hex_15.Thm_Auto_pseries_le_one_add_integral
-- name    : Auto.pseries_le_one_add_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:33.838003+00:00
-- url     : https://prove2.me/theorems/bc1561b1-01e1-458c-aaa4-2991571f1c06
-- title:
--   Auto: pseries le one add integral
-- statement:
--   The Auto construction uses the pseries le one add integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L381-L412
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L381-L412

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

theorem Auto.pseries_le_one_add_integral {p : ℝ} (hp : 1 < p) (J : ℕ) (hJ : 1 ≤ J) :
    (∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ) ^ (-p)) ≤
      1 + ∫ x in (1 : ℝ)..(J : ℝ), x ^ (-p) := by sorry
