-- Prove2me | Theorems.hex_91.hex_e7.Thm_holL_isPositive
-- name    : holL_isPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:37.369256+00:00
-- url     : https://prove2.me/theorems/91e7ce0b-ed5d-5288-8be2-da1c8634101f
-- title:
--   hol L is Positive: hol L is Positive
-- statement:
--   `L_{r,k}` is a positive operator.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1266-L1271
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1266-L1271

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (k : ℝ)
open scoped ComplexOrder

theorem holL_isPositive {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : (holL G k r).IsPositive := by sorry
