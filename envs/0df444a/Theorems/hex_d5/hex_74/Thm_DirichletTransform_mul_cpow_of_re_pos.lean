-- Prove2me | Theorems.hex_d5.hex_74.Thm_DirichletTransform_mul_cpow_of_re_pos
-- name    : DirichletTransform.mul_cpow_of_re_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:52:47.254869+00:00
-- url     : https://prove2.me/theorems/d57486ba-8c2c-5361-b1cd-f7eb04bd00be
-- title:
--   Dirichlet Transform: mul cpow of re pos
-- statement:
--   Two factors in the right half-plane have compatible principal logarithms.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L361-L371
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L361-L371

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.mul_cpow_of_re_pos {a w : ℂ} (ha : 0 < a.re) (hw : 0 < w.re) (t : ℂ) :
    (a * w) ^ t = a ^ t * w ^ t := by sorry
