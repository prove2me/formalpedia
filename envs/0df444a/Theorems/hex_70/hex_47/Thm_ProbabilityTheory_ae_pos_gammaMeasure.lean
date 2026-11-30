-- Prove2me | Theorems.hex_70.hex_47.Thm_ProbabilityTheory_ae_pos_gammaMeasure
-- name    : ProbabilityTheory.ae_pos_gammaMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:15:42.652899+00:00
-- url     : https://prove2.me/theorems/7047d2c7-8459-505e-be35-87bba571d95c
-- title:
--   Probability Theory: ae pos gamma Measure
-- statement:
--   Gamma measure is concentrated on strictly positive values.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L142-L149
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean#L142-L149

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

theorem ProbabilityTheory.ae_pos_gammaMeasure (a r : ℝ) : ∀ᵐ t ∂gammaMeasure a r, 0 < t := by sorry
