-- Prove2me | Theorems.hex_d7.hex_79.Thm_MeasureTheory_integral_stdSimplex_MvPolynomial_monomial
-- name    : MeasureTheory.integral_stdSimplex_MvPolynomial_monomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:52:14.907778+00:00
-- url     : https://prove2.me/theorems/d77963ea-2609-54b1-84e8-8ffdda5f6892
-- title:
--   Measure Theory: integral std Simplex Mv Polynomial monomial
-- statement:
--   The integral of a `MvPolynomial` monomial over the standard simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Monomial.lean#L176-L180
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Integral/Monomial.lean#L176-L180

module
public import Definitions.hex_ce.hex_65.Def_StdSimplexMeasure_Integral_Slicing
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_c1.hex_f4.Def_StdSimplexMeasure_PositiveSimplex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_60.hex_77.Def_StdSimplexMeasure_EuclideanCrossSection
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_d7.hex_9a.Def_StdSimplexMeasure_Integral_Monomial
set_option autoImplicit true
@[expose] public section
open Fintype (card)
public section
noncomputable section
open MeasureTheory
open Measure MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
open scoped Classical

theorem MeasureTheory.integral_stdSimplex_MvPolynomial_monomial (m : ι →₀ ℕ) [Nonempty ι] :
    ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, m.prod (fun i n => u i ^ n) ∂stdSimplexMeasure =
      (∏ i, Nat.factorial (m i)) / (Nat.factorial (card ι + (∑ i, m i) - 1) : ℝ) := by sorry
