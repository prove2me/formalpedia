-- Prove2me | Theorems.hex_ab.hex_ea.Thm_opODESol_spec
-- name    : opODESol_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:18:44.778022+00:00
-- url     : https://prove2.me/theorems/abeab68d-10bf-570f-8d07-00f70f5e7057
-- title:
--   op ODESol spec: op ODESol spec
-- statement:
--   `opODESol` is a solution whenever a solution exists.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L749-L755
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L749-L755

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex

theorem opODESol_spec {C : ℝ → L2N →L[ℂ] L2N} {T : Set ℝ}
    (h : ∃ W : ℝ → L2N →L[ℂ] L2N, W 0 = 1 ∧ ∀ t ∈ T, HasDerivWithinAt W (C t * W t) T t) :
    opODESol C T 0 = 1 ∧
      ∀ t ∈ T, HasDerivWithinAt (opODESol C T) (C t * opODESol C T t) T t := by sorry
