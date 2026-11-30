-- Prove2me | Theorems.hex_be.hex_3a.Thm_DirichletTransform_newtonBasis_snoc
-- name    : DirichletTransform.newtonBasis_snoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:49:17.583372+00:00
-- url     : https://prove2.me/theorems/be3a08f8-0145-565e-81aa-7def84e46b4e
-- title:
--   Dirichlet Transform: newton Basis snoc
-- statement:
--   Appending a node adds its linear factor to the Newton basis.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L278-L280
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L278-L280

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

theorem DirichletTransform.newtonBasis_snoc (z : Fin n → ℂ) (a x : ℂ) :
    newtonBasis (Fin.snoc z a) x = newtonBasis z x * (x - a) := by sorry
