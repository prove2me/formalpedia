-- Prove2me | Theorems.hex_a4.hex_69.Thm_Auto_RawStability_aux_rawAverageLpMultilinearMap_raw_ae
-- name    : Auto.RawStability.aux_rawAverageLpMultilinearMap_raw_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:02.643137+00:00
-- url     : https://prove2.me/theorems/a469d478-4380-55f8-859c-5f7057d2aca4
-- title:
--   Raw Stability: aux raw Average Lp Multilinear Map raw ae
-- statement:
--   The `Lp` value of `aux_rawAverageLpMultilinearMap` has the literal raw
--   Bochner integral as an almost-everywhere representative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L3787-L3800
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L3787-L3800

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

theorem Auto.RawStability.aux_rawAverageLpMultilinearMap_raw_ae
    {n : ℕ} (p : Fin n → ℝ≥0∞) [∀ i, Fact (1 ≤ p i)]
    (hsum : ∑ i, (p i)⁻¹ = (2 : ℝ≥0∞)⁻¹)
    (h : ℝ → ℝ) (hh : Integrable h volume) (h_nonneg : ∀ s, 0 ≤ h s)
    (m : ∀ i, Lp ℂ (p i) (volume : Measure (rteRealVector n))) :
    ((aux_rawAverageLpMultilinearMap p hsum h hh h_nonneg m :
      Lp ℂ 2 (volume : Measure (rteRealVector n))) : rteRealVector n → ℂ) =ᵐ[volume]
      complexTwistedAverage h (fun i x => m i x) := by sorry
