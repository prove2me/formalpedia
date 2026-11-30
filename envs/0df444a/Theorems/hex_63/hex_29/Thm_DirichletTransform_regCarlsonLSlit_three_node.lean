-- Prove2me | Theorems.hex_63.hex_29.Thm_DirichletTransform_regCarlsonLSlit_three_node
-- name    : DirichletTransform.regCarlsonLSlit_three_node
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:33:01.450342+00:00
-- url     : https://prove2.me/theorems/632975ac-b75f-59d9-a7eb-f680937cff08
-- title:
--   Dirichlet Transform: reg Carlson LSlit three node
-- statement:
--   Equation (3.3), allowing coincident indices and nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L91-L109
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L91-L109

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLSlit_three_node (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j k : ι) :
    (z i - z j) * regCarlsonLSlit t (b - Pi.single k 1) z +
      (z j - z k) * regCarlsonLSlit t (b - Pi.single i 1) z +
      (z k - z i) * regCarlsonLSlit t (b - Pi.single j 1) z = 0 := by sorry
