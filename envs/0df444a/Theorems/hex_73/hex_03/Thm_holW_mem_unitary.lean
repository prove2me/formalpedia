-- Prove2me | Theorems.hex_73.hex_03.Thm_holW_mem_unitary
-- name    : holW_mem_unitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:04:25.489064+00:00
-- url     : https://prove2.me/theorems/7303357f-90e0-5a0a-9f7a-8ec7af799653
-- title:
--   hol W mem unitary: hol W mem unitary
-- statement:
--   `W_r(θ)` is unitary for `θ ∈ [0, 2π]`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L818-L823
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L818-L823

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

theorem holW_mem_unitary {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {r : ℝ}
    (hr : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    holW F k r θ ∈ unitary (L2N →L[ℂ] L2N) := by sorry
