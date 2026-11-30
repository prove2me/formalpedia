-- Prove2me | Theorems.hex_77.hex_80.Thm_MeasureTheory_lintegral_eq_radial_stdSimplex
-- name    : MeasureTheory.lintegral_eq_radial_stdSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:37:57.729311+00:00
-- url     : https://prove2.me/theorems/778082c3-f1d3-493f-8283-e5df42b3904f
-- title:
--   Measure Theory: lintegral eq radial std Simplex
-- statement:
--   Radial integration for a measurable nonnegative function supported on the positive
--   orthant. The simplex measure is the coordinate-normalized one, with no Euclidean area factor.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Radial.lean#L83-L119
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Radial.lean#L83-L119

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Classical
open MeasureTheory
variable {ι : Type*} [Fintype ι]

theorem MeasureTheory.lintegral_eq_radial_stdSimplex [Nonempty ι]
    (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (hsupp : ∀ x, ¬ (∀ i, 0 ≤ x i) → f x = 0) :
    ∫⁻ x, f x = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Fintype.card ι - 1)) *
      ∫⁻ u in Convexity.StdSimplex.coordinateSet ℝ ι, f (t • u) ∂stdSimplexMeasure := by sorry
