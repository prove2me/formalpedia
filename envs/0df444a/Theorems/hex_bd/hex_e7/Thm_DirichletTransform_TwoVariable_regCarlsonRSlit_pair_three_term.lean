-- Prove2me | Theorems.hex_bd.hex_e7.Thm_DirichletTransform_TwoVariable_regCarlsonRSlit_pair_three_term
-- name    : DirichletTransform.TwoVariable.regCarlsonRSlit_pair_three_term
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:14:05.431702+00:00
-- url     : https://prove2.me/theorems/bde722b4-2731-5984-8a9f-41d5cf7a2a6c
-- title:
--   Two Variable: reg Carlson RSlit pair three term
-- statement:
--   The three-term R-recurrence, with division-free coefficients.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Associated.lean#L70-L81
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Associated.lean#L70-L81

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_2d.hex_08.Def_Carlson_R_SlitRecurrence
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
public import Definitions.hex_e6.hex_da.Def_Carlson_TwoVariable_R_Associated
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regCarlsonRSlit_pair_three_term (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) :
    (u + v + t) * regCarlsonRSlit (t + 1) (pair u v) (pair x y) -
      ((u + t) * x + (v + t) * y) * regCarlsonRSlit t (pair u v) (pair x y) +
      t * x * y * regCarlsonRSlit (t - 1) (pair u v) (pair x y) = 0 := by sorry
