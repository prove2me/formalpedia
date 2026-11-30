-- Prove2me | Theorems.hex_91.hex_3d.Thm_enorm_sum_sq_of_pairwise
-- name    : enorm_sum_sq_of_pairwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:31.380245+00:00
-- url     : https://prove2.me/theorems/913dd7b9-905e-53bb-9ad3-222f3c4ee977
-- title:
--   enorm sum sq of pairwise: enorm sum sq of pairwise
-- statement:
--   The squared norm of a finite sum with at most one nonzero term.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8011-L8029
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L8011-L8029

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex

theorem enorm_sum_sq_of_pairwise {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (f : ι → E)
    (hf : ∀ i ∈ s, ∀ k ∈ s, f i ≠ 0 → f k ≠ 0 → i = k) :
    ‖∑ i ∈ s, f i‖ₑ ^ 2 = ∑ i ∈ s, ‖f i‖ₑ ^ 2 := by sorry
