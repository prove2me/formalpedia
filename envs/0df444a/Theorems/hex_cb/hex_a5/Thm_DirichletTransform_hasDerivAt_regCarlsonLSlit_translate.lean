-- Prove2me | Theorems.hex_cb.hex_a5.Thm_DirichletTransform_hasDerivAt_regCarlsonLSlit_translate
-- name    : DirichletTransform.hasDerivAt_regCarlsonLSlit_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:39:23.856024+00:00
-- url     : https://prove2.me/theorems/cba53522-10db-507e-a679-8e5610c75211
-- title:
--   Dirichlet Transform: has Deriv At reg Carlson LSlit translate
-- statement:
--   Equation (2.10): scalar translation, locally wherever every translated node is in
--   the slit plane. No global translation or branch-crossing assumption is needed.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L151-L163
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L151-L163

module
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasDerivAt_regCarlsonLSlit_translate (t : ℂ) (b z : ι → ℂ) {x : ℂ}
    (hx : (fun i => x + z i) ∈ carlsonRSlitDomain) :
    HasDerivAt (fun y => regCarlsonLSlit t b (fun i => y + z i))
      (t * regCarlsonLSlit (t - 1) b (fun i => x + z i) +
        regCarlsonRSlit (t - 1) b (fun i => x + z i)) x := by sorry
