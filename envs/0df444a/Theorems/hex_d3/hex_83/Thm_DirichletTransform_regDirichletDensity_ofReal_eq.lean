-- Prove2me | Theorems.hex_d3.hex_83.Thm_DirichletTransform_regDirichletDensity_ofReal_eq
-- name    : DirichletTransform.regDirichletDensity_ofReal_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:33.098278+00:00
-- url     : https://prove2.me/theorems/d38312ec-a8b3-5a85-a5df-35903c111647
-- title:
--   Dirichlet Transform: reg Dirichlet Density of Real eq
-- statement:
--   For positive real parameters, the regularized complex density is the real Dirichlet
--   probability density divided by the Gamma factor of the total parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Bridge.lean#L43-L72
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Bridge.lean#L43-L72

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regDirichletDensity_ofReal_eq [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (u : ι → ℝ) :
    regDirichletDensity (fun i ↦ (b i : ℂ)) u =
      (dirichletPdfReal b u : ℂ) / Gamma (∑ i, (b i : ℂ)) := by sorry
