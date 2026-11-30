-- Prove2me | Theorems.hex_b0.hex_9a.Thm_Auto_aux_nCT_multipleErgodicAverage_eq_aux_ergodicAverage
-- name    : Auto.aux_nCT_multipleErgodicAverage_eq_aux_ergodicAverage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:39:23.892773+00:00
-- url     : https://prove2.me/theorems/b09a6d5e-97b6-5473-8dfe-acbfca6533b6
-- title:
--   Auto: aux n CT multiple Ergodic Average eq aux ergodic Average
-- statement:
--   The Auto construction uses the aux n CT multiple Ergodic Average eq aux ergodic Average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L6049-L6066
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L6049-L6066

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

theorem Auto.aux_nCT_multipleErgodicAverage_eq_aux_ergodicAverage
    {X : Type u} [MeasurableSpace X] {μ : Measure X} {n N : ℕ}
    (S : aux_ErgodicSystem X μ n) (f : Fin n → X → ℂ) :
    nCT.multipleErgodicAverage f S.transformation N = aux_ergodicAverage S N f := by sorry
