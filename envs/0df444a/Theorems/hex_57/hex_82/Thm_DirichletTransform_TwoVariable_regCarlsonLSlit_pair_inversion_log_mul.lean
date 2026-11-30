-- Prove2me | Theorems.hex_57.hex_82.Thm_DirichletTransform_TwoVariable_regCarlsonLSlit_pair_inversion_log_mul
-- name    : DirichletTransform.TwoVariable.regCarlsonLSlit_pair_inversion_log_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:51:00.08356+00:00
-- url     : https://prove2.me/theorems/5782f3ca-260e-5cd0-977e-b6081890b1b6
-- title:
--   Two Variable: reg Carlson LSlit pair inversion log mul
-- statement:
--   The paper's `log (x * y)` form of (2.11), on its branch-safe right half-plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L/Inversion.lean#L46-L59
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L/Inversion.lean#L46-L59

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

theorem DirichletTransform.TwoVariable.regCarlsonLSlit_pair_inversion_log_mul (t u v : ℂ) {x y : ℂ}
    (hx : 0 < x.re) (hy : 0 < y.re) :
    regCarlsonLSlit t (pair u v) (pair x y) =
      log (x * y) * regCarlsonRSlit t (pair u v) (pair x y) -
        x ^ (t + v) * y ^ (t + u) *
          regCarlsonLSlit (-u - v - t) (pair v u) (pair x y) := by sorry
