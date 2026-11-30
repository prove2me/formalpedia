-- Prove2me | Theorems.hex_4e.hex_e7.Thm_ProbabilityTheory_integral_dirichletMeasure_two_coordinates
-- name    : ProbabilityTheory.integral_dirichletMeasure_two_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:27:39.174451+00:00
-- url     : https://prove2.me/theorems/4ee705a6-cc57-520f-ad69-5d8022adefed
-- title:
--   Probability Theory: integral dirichlet Measure two coordinates
-- statement:
--   The mixed raw moment of two distinct coordinates under a Dirichlet measure.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Moments.lean#L195-L244
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Moments.lean#L195-L244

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

theorem ProbabilityTheory.integral_dirichletMeasure_two_coordinates
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) {i j : ι} (hij : i ≠ j) :
    ∫ u, u i * u j ∂(dirichletMeasure b) =
      b i * b j / ((∑ k, b k) * (∑ k, b k + 1)) := by sorry
