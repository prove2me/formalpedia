-- Prove2me | Theorems.hex_b4.hex_68.Thm_Auto_aux_realErgodicAverage_sub_aestronglyMeasurable
-- name    : Auto.aux_realErgodicAverage_sub_aestronglyMeasurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:26:57.751387+00:00
-- url     : https://prove2.me/theorems/b4685320-d8af-5bfb-8585-79ff3e41d65c
-- title:
--   Auto: aux real Ergodic Average sub aestrongly Measurable
-- statement:
--   The Auto construction uses the aux real Ergodic Average sub aestrongly Measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5375-L5382
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5375-L5382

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

theorem Auto.aux_realErgodicAverage_sub_aestronglyMeasurable {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (S : aux_ErgodicSystem X μ n) (N M : ℕ) (f : Fin n → X → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ aux_realErgodicAverage S N f x -
      aux_realErgodicAverage S M f x) μ := by sorry
