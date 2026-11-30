-- Prove2me | Theorems.hex_aa.hex_53.Thm_holA_pos
-- name    : holA_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:22:40.442383+00:00
-- url     : https://prove2.me/theorems/aa536775-bea5-5280-97f9-2cca0a155a6e
-- title:
--   hol A pos: hol A pos
-- statement:
--   For `0 < r < 1` the quadratic form of `A_r` is strictly positive
--   on nonzero vectors.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1346-L1370
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1346-L1370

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

theorem holA_pos (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : InjOn G (ball 0 1))
    (hk : k ≠ 0) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {z : L2N} (hz : z ≠ 0) :
    0 < RCLike.re ⟪z, holA G k r z⟫_ℂ := by sorry
