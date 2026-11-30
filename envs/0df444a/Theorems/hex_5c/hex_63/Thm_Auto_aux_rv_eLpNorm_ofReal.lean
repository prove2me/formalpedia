-- Prove2me | Theorems.hex_5c.hex_63.Thm_Auto_aux_rv_eLpNorm_ofReal
-- name    : Auto.aux_rv_eLpNorm_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:47.388487+00:00
-- url     : https://prove2.me/theorems/5c63e87a-1ef6-5c90-b1ba-b9f04f0fbb29
-- title:
--   Auto: aux rv e Lp Norm of Real
-- statement:
--   Passing a real-valued function through the canonical inclusion into `ℂ` preserves
--   every extended `Lᵖ` norm.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4571-L4576
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L4571-L4576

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

theorem Auto.aux_rv_eLpNorm_ofReal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : ℝ≥0∞) (f : X → ℝ) :
    eLpNorm (fun x ↦ (f x : ℂ)) q μ = eLpNorm f q μ := by sorry
