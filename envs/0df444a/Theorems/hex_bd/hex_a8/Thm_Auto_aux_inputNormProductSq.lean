-- Prove2me | Theorems.hex_bd.hex_a8.Thm_Auto_aux_inputNormProductSq
-- name    : Auto.aux_inputNormProductSq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:45.437459+00:00
-- url     : https://prove2.me/theorems/bda87fa5-f841-5be1-b06e-e68bc237cd0d
-- title:
--   Auto: aux input Norm Product Sq
-- statement:
--   The Auto construction uses the aux input Norm Product Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5817-L5828
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L5817-L5828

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

theorem Auto.aux_inputNormProductSq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (f : Fin n → X → ℂ)
    (hf : ∀ i, MemLp (f i) (2 * n : ℝ≥0∞) μ) :
    ∏ i, eLpNorm (f i) (2 * n : ℝ≥0∞) μ ^ 2 =
      ENNReal.ofReal (∏ i, (eLpNorm (f i) (2 * n : ℝ≥0∞) μ).toReal ^ 2) := by sorry
