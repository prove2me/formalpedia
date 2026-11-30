-- Prove2me | Theorems.hex_5c.hex_8d.Thm_Auto_eLpNorm_complexComponent_le
-- name    : Auto.eLpNorm_complexComponent_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:38:56.610293+00:00
-- url     : https://prove2.me/theorems/5c8d203a-b515-5dc6-8fc0-e7537fad77d9
-- title:
--   Auto: e Lp Norm complex Component le
-- statement:
--   A real/imaginary component does not increase the `L^p` norm.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2366-L2374
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2366-L2374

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

theorem Auto.eLpNorm_complexComponent_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (ε : Fin n → Fin 2) (f : Fin n → X → ℂ)
    (p : ℝ≥0∞) (i : Fin n) :
    eLpNorm (complexComponent ε f i) p μ ≤ eLpNorm (f i) p μ := by sorry
