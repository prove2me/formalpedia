-- Prove2me | Theorems.hex_50.hex_03.Thm_Auto_complexComponent_memLp
-- name    : Auto.complexComponent_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T02:11:29.57847+00:00
-- url     : https://prove2.me/theorems/50033b24-ac53-5ec6-953f-817d273f7bf5
-- title:
--   Auto: complex Component mem Lp
-- statement:
--   Each real/imaginary component of an `L^p` input is again in `L^p`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2356-L2363
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2356-L2363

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

theorem Auto.complexComponent_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (ε : Fin n → Fin 2) (f : Fin n → X → ℂ)
    {p : ℝ≥0∞} (hf : ∀ i, MemLp (f i) p μ) (i : Fin n) :
    MemLp (complexComponent ε f i) p μ := by sorry
