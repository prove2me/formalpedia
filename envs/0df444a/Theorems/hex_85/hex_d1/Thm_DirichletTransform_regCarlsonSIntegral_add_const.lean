-- Prove2me | Theorems.hex_85.hex_d1.Thm_DirichletTransform_regCarlsonSIntegral_add_const
-- name    : DirichletTransform.regCarlsonSIntegral_add_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:02:51.72794+00:00
-- url     : https://prove2.me/theorems/85d18843-317c-46ad-aaa8-61afdce245f4
-- title:
--   Dirichlet Transform: reg Carlson SIntegral add const
-- statement:
--   Translating every variable by `a` multiplies the native regularized `S` integral by
--   `exp a`.  This is Carlson's exponential translation identity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Properties.lean#L23-L33
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Properties.lean#L23-L33

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_7f.hex_8b.Def_Carlson_S_Properties
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonSIntegral_add_const (b z : ι → ℂ) (a : ℂ) :
    regCarlsonSIntegral b (fun i ↦ z i + a) = exp a * regCarlsonSIntegral b z := by sorry
