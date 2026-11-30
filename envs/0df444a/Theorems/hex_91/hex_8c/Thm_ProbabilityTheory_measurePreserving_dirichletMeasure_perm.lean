-- Prove2me | Theorems.hex_91.hex_8c.Thm_ProbabilityTheory_measurePreserving_dirichletMeasure_perm
-- name    : ProbabilityTheory.measurePreserving_dirichletMeasure_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:58:23.828847+00:00
-- url     : https://prove2.me/theorems/918c6526-44bd-5820-a630-d3245efd1107
-- title:
--   Probability Theory: measure Preserving dirichlet Measure perm
-- statement:
--   Permuting coordinates together with parameters is a measure-preserving transformation of
--   `dirichletMeasure`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L301-L324
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean#L301-L324

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical

theorem ProbabilityTheory.measurePreserving_dirichletMeasure_perm (b : ι → ℝ) (σ : Equiv.Perm ι) :
  MeasurePreserving (fun x => x ∘ σ)
    (dirichletMeasure b) (dirichletMeasure (b ∘ σ)) := by sorry
