-- Prove2me | Theorems.hex_7e.hex_91.Thm_ProbabilityTheory_measurable_simplexNormalize
-- name    : ProbabilityTheory.measurable_simplexNormalize
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:05:46.157161+00:00
-- url     : https://prove2.me/theorems/7e917786-6c60-4f76-9e7d-f9b2b5e82052
-- title:
--   Probability Theory: measurable simplex Normalize
-- statement:
--   The Probability Theory construction uses the measurable simplex Normalize property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L125-L127
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L125-L127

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

theorem ProbabilityTheory.measurable_simplexNormalize : Measurable (simplexNormalize (ι := ι)) := by sorry
