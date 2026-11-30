-- Prove2me | Theorems.hex_c1.hex_9f.Thm_eq_zero_of_holW_apply_zero
-- name    : eq_zero_of_holW_apply_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:13:07.002362+00:00
-- url     : https://prove2.me/theorems/c19f3637-67da-5e56-ade7-9a13ddf34786
-- title:
--   eq zero of hol W apply zero: eq zero of hol W apply zero
-- statement:
--   If the zeroth component of `W_r(θ) z`
--   vanishes for all `θ ∈ [0, 2π]`, then `z = 0`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1302-L1342
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1302-L1342

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem eq_zero_of_holW_apply_zero (hG : DifferentiableOn ℂ G (ball 0 1))
    (hinj : InjOn G (ball 0 1)) (hk : k ≠ 0) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (z : L2N)
    (h0 : ∀ θ ∈ Icc 0 (2 * π), holW G k r θ z 0 = 0) : z = 0 := by sorry
