-- Prove2me | Theorems.hex_9f.hex_c8.Thm_DirichletTransform_TwoVariable_regCarlsonRSlit_pair_contiguous
-- name    : DirichletTransform.TwoVariable.regCarlsonRSlit_pair_contiguous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:05:03.287271+00:00
-- url     : https://prove2.me/theorems/9fc81b94-39fb-5b68-962e-eceb1d2d9c9f
-- title:
--   Two Variable: reg Carlson RSlit pair contiguous
-- statement:
--   The first two-node contiguous R-relation, without parameter denominators.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Associated.lean#L17-L27
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Associated.lean#L17-L27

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

theorem DirichletTransform.TwoVariable.regCarlsonRSlit_pair_contiguous (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) :
    u * (y - x) * regCarlsonRSlit t (pair (u + 1) v) (pair x y) =
      y * regCarlsonRSlit t (pair u v) (pair x y) -
        regCarlsonRSlit (t + 1) (pair u v) (pair x y) := by sorry
