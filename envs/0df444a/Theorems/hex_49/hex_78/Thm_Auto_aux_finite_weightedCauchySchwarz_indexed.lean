-- Prove2me | Theorems.hex_49.hex_78.Thm_Auto_aux_finite_weightedCauchySchwarz_indexed
-- name    : Auto.aux_finite_weightedCauchySchwarz_indexed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:06.687195+00:00
-- url     : https://prove2.me/theorems/4978bd0c-8a2c-5b66-89e7-a4f5d33ee82f
-- title:
--   Auto: aux finite weighted Cauchy Schwarz indexed
-- statement:
--   Auxiliary finite-index weighted Cauchy--Schwarz estimate with both factors
--   depending on the finite index.  This variant is needed when the second
--   factor contains the bump associated to the same `j` as the kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L305-L423
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L305-L423

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_finite_weightedCauchySchwarz_indexed
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (J : ℕ)
    (r w A B : Fin J → α → ℝ)
    (hw : ∀ j x, 0 ≤ w j x)
    (hrw : ∀ j x, |r j x| ≤ w j x)
    (hA : ∀ j, MemLp (fun x => Real.sqrt (w j x) * A j x) 2 μ)
    (hB : ∀ j, MemLp (fun x => Real.sqrt (w j x) * B j x) 2 μ)
    (hrAB : ∀ j, Integrable (fun x => r j x * A j x * B j x) μ) :
    |∑ j, ∫ x, r j x * A j x * B j x ∂μ| ^ 2 ≤
      (∑ j, ∫ x, |Real.sqrt (w j x) * A j x| ^ (2 : ℝ) ∂μ) *
        (∑ j, ∫ x, |Real.sqrt (w j x) * B j x| ^ (2 : ℝ) ∂μ) := by sorry
