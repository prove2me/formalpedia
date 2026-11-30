-- Prove2me | Theorems.hex_99.hex_db.Thm_PolyaBridge_CoreMinmax_formMinmaxOn_eq_top_of_dense
-- name    : PolyaBridge.CoreMinmax.formMinmaxOn_eq_top_of_dense
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:49.669449+00:00
-- url     : https://prove2.me/theorems/99dbce70-8a29-5c03-bd76-f1b133cb0ded
-- title:
--   Core Minmax: form Minmax On eq top of dense
-- statement:
--   A dense form core has exactly the same positive-index min-max values as the
--   whole form domain. The energy remains the supplied continuous bilinear form.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5481-L5492
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5481-L5492

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PolyaBridge.CoreMinmax.formMinmaxOn_eq_top_of_dense (B : V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (S : Submodule ℝ V) (hS : Dense (S : Set V)) {j : ℕ} (hj : 0 < j) :
    formMinmaxOn B J S j = formMinmaxOn B J ⊤ j := by sorry
