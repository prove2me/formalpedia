-- Prove2me | Theorems.hex_be.hex_4b.Thm_Auto_aux_realErgodicAverage_aestronglyMeasurable
-- name    : Auto.aux_realErgodicAverage_aestronglyMeasurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:51.960261+00:00
-- url     : https://prove2.me/theorems/be4babde-f4d0-5307-8df5-a8534900b165
-- title:
--   Auto: aux real Ergodic Average aestrongly Measurable
-- statement:
--   Measurability of a real multiple ergodic average, used to turn finite
--   jump-energy estimates into `MemLp` facts for complexification.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5359-L5373
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5359-L5373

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

theorem Auto.aux_realErgodicAverage_aestronglyMeasurable {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (S : aux_ErgodicSystem X μ n) (N : ℕ) (f : Fin n → X → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (aux_realErgodicAverage S N f) μ := by sorry
