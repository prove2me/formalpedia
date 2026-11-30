-- Prove2me | Theorems.hex_5a.hex_01.Thm_DirichletTransform_carlsonUnweightedAverage_const
-- name    : DirichletTransform.carlsonUnweightedAverage_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:12:29.459699+00:00
-- url     : https://prove2.me/theorems/5a01eed6-8168-5d4c-a499-25b9d4836372
-- title:
--   Dirichlet Transform: carlson Unweighted Average const
-- statement:
--   Averaging at a constant vector of nodes is evaluation at that node.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L54-L71
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L54-L71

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

theorem DirichletTransform.carlsonUnweightedAverage_const [Nonempty ι] (f : ℂ → ℂ) (w : ℂ) :
    carlsonUnweightedAverage (fun _ : ι ↦ w) f = f w := by sorry
