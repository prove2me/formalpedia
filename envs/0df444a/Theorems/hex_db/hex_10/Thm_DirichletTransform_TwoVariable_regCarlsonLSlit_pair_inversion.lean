-- Prove2me | Theorems.hex_db.hex_10.Thm_DirichletTransform_TwoVariable_regCarlsonLSlit_pair_inversion
-- name    : DirichletTransform.TwoVariable.regCarlsonLSlit_pair_inversion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:22:25.165785+00:00
-- url     : https://prove2.me/theorems/db10638d-65dc-541e-b064-8f5ef663e643
-- title:
--   Two Variable: reg Carlson LSlit pair inversion
-- statement:
--   Carlson (1987), (2.11), in branch-correct form on the entire product slit plane.
--   No Gamma-regularity assumptions are needed for these regularized functions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L/Inversion.lean#L20-L43
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L/Inversion.lean#L20-L43

module
public import Definitions.hex_f9.hex_56.Def_Carlson_TwoVariable_R_Inversion
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_f8.hex_00.Def_Carlson_TwoVariable_L_Inversion
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regCarlsonLSlit_pair_inversion (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) :
    regCarlsonLSlit t (pair u v) (pair x y) =
      (log x + log y) * regCarlsonRSlit t (pair u v) (pair x y) -
        x ^ (t + v) * y ^ (t + u) *
          regCarlsonLSlit (-u - v - t) (pair v u) (pair x y) := by sorry
