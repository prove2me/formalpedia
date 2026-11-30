-- Prove2me | Theorems.hex_b7.hex_68.Thm_holR_mem_unitary
-- name    : holR_mem_unitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:50:47.571624+00:00
-- url     : https://prove2.me/theorems/b768aa21-e8a4-5a60-a268-ac5e8187d074
-- title:
--   hol R mem unitary: hol R mem unitary
-- statement:
--   `R_r` is unitary for `r ∈ [0, 1)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L826-L833
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L826-L833

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (F : ℂ → ℂ) (k : ℝ)
variable {F}

theorem holR_mem_unitary {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hseg : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) ∈ U) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    holR F k r ∈ unitary (L2N →L[ℂ] L2N) := by sorry
