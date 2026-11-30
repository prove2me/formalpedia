-- Prove2me | Theorems.hex_70.hex_5d.Thm_DirichletTransform_carlsonDirichletAverage_iteratedDeriv_exp
-- name    : DirichletTransform.carlsonDirichletAverage_iteratedDeriv_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:16:08.377493+00:00
-- url     : https://prove2.me/theorems/705dced5-7d69-5b43-8167-b501ab1b8cb7
-- title:
--   Dirichlet Transform: carlson Dirichlet Average iterated Deriv exp
-- statement:
--   Carlson's Theorem 5.8-2 for the unregularized native integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L89-L95
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L89-L95

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonDirichletAverage_iteratedDeriv_exp
    (n : ℕ) (b z : ι → ℂ) :
    Gamma (∑ i, b i) *
        regCarlsonDirichletAverage b z (iteratedDeriv n exp) =
      carlsonSIntegral b z := by sorry
