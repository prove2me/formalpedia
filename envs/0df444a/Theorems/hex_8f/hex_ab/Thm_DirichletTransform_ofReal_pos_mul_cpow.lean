-- Prove2me | Theorems.hex_8f.hex_ab.Thm_DirichletTransform_ofReal_pos_mul_cpow
-- name    : DirichletTransform.ofReal_pos_mul_cpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:49:25.671399+00:00
-- url     : https://prove2.me/theorems/8fab16ac-f015-4ce7-b868-fe50eb1c39d0
-- title:
--   Dirichlet Transform: of Real pos mul cpow
-- statement:
--   Positive-real scaling commutes with the principal complex power.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L310-L318
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L310-L318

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

theorem DirichletTransform.ofReal_pos_mul_cpow (t w : ℂ) {a : ℝ} (ha : 0 < a) (hw : w ≠ 0) :
    ((a : ℂ) * w) ^ t = (a : ℂ) ^ t * w ^ t := by sorry
