-- Prove2me | Theorems.hex_7d.hex_5b.Thm_DirichletTransform_TwoVariable_regCarlsonLSlit_pair_three_term_mixed_div
-- name    : DirichletTransform.TwoVariable.regCarlsonLSlit_pair_three_term_mixed_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:49:39.39853+00:00
-- url     : https://prove2.me/theorems/7d5b794b-fd89-5236-bffb-9cf67779d8a8
-- title:
--   Two Variable: reg Carlson LSlit pair three term mixed div
-- statement:
--   The quotient form printed in (3.10), with its necessary exponent exclusions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L/Associated.lean#L75-L83
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L/Associated.lean#L75-L83

module
public import Definitions.hex_e6.hex_da.Def_Carlson_TwoVariable_R_Associated
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_f5.hex_9f.Def_Carlson_TwoVariable_L_Associated
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regCarlsonLSlit_pair_three_term_mixed_div (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) (ht : t ≠ 0) (ht₁ : t + 1 ≠ 0) :
    (u + v + t) * regCarlsonLSlit (t + 1) (pair u v) (pair x y) -
      ((u + t) * x + (v + t) * y) * regCarlsonLSlit t (pair u v) (pair x y) +
      t * x * y * regCarlsonLSlit (t - 1) (pair u v) (pair x y) =
      (x - y) ^ 2 / (t * (t + 1)) * carlsonPartialDeriv 0
        (carlsonPartialDeriv 1 (regCarlsonRSlit (t + 1) (pair u v))) (pair x y) := by sorry
