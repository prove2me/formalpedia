-- Prove2me | Theorems.hex_a9.hex_fb.Thm_Auto_aux_finite_weightedCauchySchwarz
-- name    : Auto.aux_finite_weightedCauchySchwarz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:04:04.964392+00:00
-- url     : https://prove2.me/theorems/a9fb4503-3c2d-5b42-ac3e-31517f571995
-- title:
--   Auto: aux finite weighted Cauchy Schwarz
-- statement:
--   Auxiliary finite-index weighted Cauchy--Schwarz estimate.  It aggregates the
--   individual weighted estimates after the finite `j`-sum in Proposition
--   `Auto.singlyCancellativeKernel_memW0`; it is used immediately by
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L180-L298
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L180-L298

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

theorem Auto.aux_finite_weightedCauchySchwarz
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (J : ℕ)
    (r w A : Fin J → α → ℝ) (B : α → ℝ)
    (hw : ∀ j x, 0 ≤ w j x)
    (hrw : ∀ j x, |r j x| ≤ w j x)
    (hA : ∀ j, MemLp (fun x => Real.sqrt (w j x) * A j x) 2 μ)
    (hB : ∀ j, MemLp (fun x => Real.sqrt (w j x) * B x) 2 μ)
    (hrAB : ∀ j, Integrable (fun x => r j x * A j x * B x) μ) :
    |∑ j, ∫ x, r j x * A j x * B x ∂μ| ^ 2 ≤
      (∑ j, ∫ x, |Real.sqrt (w j x) * A j x| ^ (2 : ℝ) ∂μ) *
        (∑ j, ∫ x, |Real.sqrt (w j x) * B x| ^ (2 : ℝ) ∂μ) := by sorry
