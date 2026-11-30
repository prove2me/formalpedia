-- Prove2me | Theorems.hex_b6.hex_92.Thm_apply_zero_eq_inner
-- name    : apply_zero_eq_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:29:28.302689+00:00
-- url     : https://prove2.me/theorems/b692e5d0-55de-59b1-811d-a4c5b24e66d1
-- title:
--   apply zero eq inner: apply zero eq inner
-- statement:
--   The apply zero eq inner construction uses the apply zero eq inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L109-L110
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L109-L110

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem apply_zero_eq_inner (W : L2N →L[ℂ] L2N) (x : L2N) : W x 0 = ⟪star W e0, x⟫_ℂ := by sorry
