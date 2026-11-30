-- Prove2me | Theorems.hex_70.hex_f7.Thm_Auto_aux_rv_complexTwistedAverage_ofReal
-- name    : Auto.aux_rv_complexTwistedAverage_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:40.818291+00:00
-- url     : https://prove2.me/theorems/70f7ca53-740f-556a-a46e-7337c8fd52de
-- title:
--   Auto: aux rv complex Twisted Average of Real
-- statement:
--   The Auto construction uses the aux rv complex Twisted Average of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4518-L4531
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4518-L4531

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

theorem Auto.aux_rv_complexTwistedAverage_ofReal {n : ℕ} (χ : ℝ → ℝ)
    (f : Fin n → rteRealVector n → ℝ) (x : rteRealVector n) :
    complexTwistedAverage χ (fun i y ↦ (f i y : ℂ)) x =
      (Auto.rteTwistedAverage χ f x : ℂ) := by sorry
