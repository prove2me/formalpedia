-- Prove2me | Theorems.hex_b8.hex_fd.Thm_DirichletTransform_newtonBasis_prepend
-- name    : DirichletTransform.newtonBasis_prepend
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:48:38.808476+00:00
-- url     : https://prove2.me/theorems/b8fde572-837b-5617-bbb1-79cf07fc8511
-- title:
--   Dirichlet Transform: newton Basis prepend
-- statement:
--   Prepending a node adds the corresponding linear factor to the Newton basis.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L273-L275
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L273-L275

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

theorem DirichletTransform.newtonBasis_prepend (z : Fin n → ℂ) (a x : ℂ) :
    newtonBasis (prependNewtonNode a z) x = (x - a) * newtonBasis z x := by sorry
