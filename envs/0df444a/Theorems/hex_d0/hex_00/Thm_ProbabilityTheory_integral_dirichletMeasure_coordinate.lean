-- Prove2me | Theorems.hex_d0.hex_00.Thm_ProbabilityTheory_integral_dirichletMeasure_coordinate
-- name    : ProbabilityTheory.integral_dirichletMeasure_coordinate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:09:07.930053+00:00
-- url     : https://prove2.me/theorems/d00027f4-920d-5794-8617-0595db93fe4e
-- title:
--   Probability Theory: integral dirichlet Measure coordinate
-- statement:
--   The mean of a single `u i`; a specialization of monomial integration.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Moments.lean#L131-L165
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Moments.lean#L131-L165

module
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_6e.hex_35.Def_Dirichlet_Real_Moments
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.integral_dirichletMeasure_coordinate
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (i : ι) :
    ∫ u, (u i) ∂(dirichletMeasure b) = (b i) / (∑ j, b j) := by sorry
