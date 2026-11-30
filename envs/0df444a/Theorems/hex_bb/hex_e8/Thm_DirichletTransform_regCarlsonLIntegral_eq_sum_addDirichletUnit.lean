-- Prove2me | Theorems.hex_bb.hex_e8.Thm_DirichletTransform_regCarlsonLIntegral_eq_sum_addDirichletUnit
-- name    : DirichletTransform.regCarlsonLIntegral_eq_sum_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:57:04.539171+00:00
-- url     : https://prove2.me/theorems/bbe89771-e840-5006-925b-f08c3f10404f
-- title:
--   Dirichlet Transform: reg Carlson LIntegral eq sum add Dirichlet Unit
-- statement:
--   The first associated relation on the native convergence region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L61-L67
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L61-L67

module
public import Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLIntegral_eq_sum_addDirichletUnit (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonLIntegral t b z =
      ∑ i, b i * regCarlsonLIntegral t (addDirichletUnit b i) z := by sorry
