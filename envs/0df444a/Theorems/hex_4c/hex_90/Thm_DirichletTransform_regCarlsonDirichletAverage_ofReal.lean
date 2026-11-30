-- Prove2me | Theorems.hex_4c.hex_90.Thm_DirichletTransform_regCarlsonDirichletAverage_ofReal
-- name    : DirichletTransform.regCarlsonDirichletAverage_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:46:24.526811+00:00
-- url     : https://prove2.me/theorems/4c900746-a29e-5c5a-a9f7-9c166bc9071a
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average of Real
-- statement:
--   On positive real parameters, the regularized complex Carlson integral is the Dirichlet
--   probability average divided by the Gamma factor of the total parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Bridge.lean#L31-L35
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Bridge.lean#L31-L35

module
public import Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonDirichletAverage_ofReal [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (z : ι → ℂ) (f : ℂ → ℂ) :
    regCarlsonDirichletAverage (fun i ↦ (b i : ℂ)) z f =
      realCarlsonDirichletAverage b z f / Gamma (∑ i, (b i : ℂ)) := by sorry
