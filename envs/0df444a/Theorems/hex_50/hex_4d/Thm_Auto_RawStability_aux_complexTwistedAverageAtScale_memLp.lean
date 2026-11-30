-- Prove2me | Theorems.hex_50.hex_4d.Thm_Auto_RawStability_aux_complexTwistedAverageAtScale_memLp
-- name    : Auto.RawStability.aux_complexTwistedAverageAtScale_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T02:13:45.087283+00:00
-- url     : https://prove2.me/theorems/504d896f-757f-4419-b13f-0ebba7903681
-- title:
--   Raw Stability: aux complex Twisted Average At Scale mem Lp
-- statement:
--   The raw scaled unit-interval average is an `L²` representative for every
--   finite tuple of admissible `Lp` inputs.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L3374-L3383
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L3374-L3383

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
open Auto.RawStability

theorem Auto.RawStability.aux_complexTwistedAverageAtScale_memLp
    {n : ℕ} (p : Fin n → ℝ≥0∞)
    (hsum : ∑ i, (p i)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (f : Fin n → rteRealVector n → ℂ) (hf : ∀ i, MemLp (f i) (p i) volume)
    {t : ℝ} (ht : 0 < t) :
    MemLp (complexTwistedAverageAtScale t unitIntervalKernel f) 2 volume := by sorry
