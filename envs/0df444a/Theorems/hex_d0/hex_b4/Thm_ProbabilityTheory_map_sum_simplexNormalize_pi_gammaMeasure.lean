-- Prove2me | Theorems.hex_d0.hex_b4.Thm_ProbabilityTheory_map_sum_simplexNormalize_pi_gammaMeasure
-- name    : ProbabilityTheory.map_sum_simplexNormalize_pi_gammaMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:42:48.955308+00:00
-- url     : https://prove2.me/theorems/d0b41e46-f922-511e-8ac3-56ae6934200b
-- title:
--   Probability Theory: map sum simplex Normalize pi gamma Measure
-- statement:
--   The joint law of the total and normalized coordinates under a product of Gamma measures.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L163-L208
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L163-L208

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Definitions.hex_00.hex_15.Def_Dirichlet_Gamma
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.map_sum_simplexNormalize_pi_gammaMeasure [Nonempty ι] {b : ι → ℝ}
    (hb : b ∈ mvRealBetaDomain) {r : ℝ} (hr : 0 < r) :
    (Measure.pi (fun i => gammaMeasure (b i) r)).map
        (fun x => (∑ i, x i, simplexNormalize x)) =
      (gammaMeasure (∑ i, b i) r).prod (dirichletMeasure b) := by sorry
