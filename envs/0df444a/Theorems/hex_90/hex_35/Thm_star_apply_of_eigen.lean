-- Prove2me | Theorems.hex_90.hex_35.Thm_star_apply_of_eigen
-- name    : star_apply_of_eigen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:21:18.788514+00:00
-- url     : https://prove2.me/theorems/9035535f-4feb-484a-91d8-c54b3c421885
-- title:
--   star apply of eigen: star apply of eigen
-- statement:
--   For a unitary `U` with `U k = e k`, `U* k = conj e • k`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3450-L3459
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3450-L3459

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem star_apply_of_eigen {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) {e : ℂ}
    (he : ‖e‖ = 1) {k : E} (hk : U k = e • k) : star U k = conj e • k := by sorry
