-- Prove2me | Theorems.hex_8b.hex_62.Thm_DirichletTransform_carlsonDividedDifference_const
-- name    : DirichletTransform.carlsonDividedDifference_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:44:32.374623+00:00
-- url     : https://prove2.me/theorems/8b62988e-a3ca-54ff-93c2-4145d10eb6b0
-- title:
--   Dirichlet Transform: carlson Divided Difference const
-- statement:
--   If all nodes coincide, Carlson's divided difference is the corresponding Taylor
--   coefficient.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L258-L261
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L258-L261

module
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonDividedDifference_const (n : ℕ) (f : ℂ → ℂ) (w : ℂ) :
    carlsonDividedDifference n f (fun _ ↦ w) =
      iteratedDeriv n f w / (n.factorial : ℂ) := by sorry
