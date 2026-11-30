-- Prove2me | Theorems.hex_ab.hex_95.Thm_hasDerivAt_psi
-- name    : hasDerivAt_psi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:36.752662+00:00
-- url     : https://prove2.me/theorems/ab9554d4-6320-5e37-8d83-73873394a2ab
-- title:
--   has Deriv At psi: has Deriv At psi
-- statement:
--   The derivative at `0` of `ζ ↦ mob (-w) ((mob (-c) ζ)²)` when `w = -c²`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2690-L2729
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2690-L2729

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set

theorem hasDerivAt_psi {c : ℂ} (hc : ‖c‖ < 1) :
    HasDerivAt (fun ζ => mob (-(-c ^ 2)) (mob (-c) ζ ^ 2))
      (2 * c / (1 + (starRingEnd ℂ) c * c)) 0 := by sorry
