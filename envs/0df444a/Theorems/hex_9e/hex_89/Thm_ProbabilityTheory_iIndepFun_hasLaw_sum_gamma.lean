-- Prove2me | Theorems.hex_9e.hex_89.Thm_ProbabilityTheory_iIndepFun_hasLaw_sum_gamma
-- name    : ProbabilityTheory.iIndepFun.hasLaw_sum_gamma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:20:38.745564+00:00
-- url     : https://prove2.me/theorems/9e89e6f9-05a6-5a90-8df1-af85f229c3cf
-- title:
--   i Indep Fun: has Law sum gamma
-- statement:
--   The sum of independent Gamma variables with a common rate is Gamma-distributed,
--   with shape the sum of the shapes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L230-L235
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L230-L235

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
variable [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ι → Ω → ℝ} {b : ι → ℝ} {r : ℝ}

theorem ProbabilityTheory.iIndepFun.hasLaw_sum_gamma
    (h : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gammaMeasure (b i) r) P)
    (hb : b ∈ mvRealBetaDomain) (hr : 0 < r) :
    HasLaw (fun ω => ∑ i, X i ω) (gammaMeasure (∑ i, b i) r) P := by sorry
