-- Prove2me | Theorems.hex_49.hex_7d.Thm_DirichletTransform_newtonPrecedingNodes_init_castSucc
-- name    : DirichletTransform.newtonPrecedingNodes_init_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:49:31.276228+00:00
-- url     : https://prove2.me/theorems/497d798a-b1fd-4d96-a439-1659f31a15f0
-- title:
--   Dirichlet Transform: newton Preceding Nodes init cast Succ
-- statement:
--   The Dirichlet Transform construction uses the newton Preceding Nodes init cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L290-L294
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/NewtonTaylor.lean#L290-L294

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

theorem DirichletTransform.newtonPrecedingNodes_init_castSucc (z : Fin (p + 1) → ℂ)
    (n : Fin p) :
    newtonPrecedingNodes z n.castSucc =
      newtonPrecedingNodes (Fin.init z) n := by sorry

attribute [defeq] DirichletTransform.newtonPrecedingNodes_init_castSucc
