-- Prove2me | Theorems.hex_67.hex_b8.Thm_Malliavin_CameronMartin_realDensity_neg_eq_div_ae
-- name    : Malliavin.CameronMartin.realDensity_neg_eq_div_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:54:49.460408+00:00
-- url     : https://prove2.me/theorems/67b81afd-3961-5308-951c-df8af2dc89e6
-- title:
--   Cameron Martin: real Density neg eq div ae
-- statement:
--   The real density of the opposite shift is a reciprocal density, almost everywhere.
--
--   Source: https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CameronMartinTheorem.lean#L179-L184
-- source:
--   https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CameronMartinTheorem.lean#L179-L184

import Definitions.hex_21.hex_48.Def_Malliavin_CameronMartin
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Definitions.hex_cf.hex_aa.Def_Malliavin_CameronMartinTheorem
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Real Topology
noncomputable section
universe u v u_1 u_2 u_3 u_4 u_5 u_6 u_8
open Malliavin Malliavin.CameronMartin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  (μ : Measure W) [IsGaussian μ]
omit [CompleteSpace W] [SecondCountableTopology W]

theorem Malliavin.CameronMartin.realDensity_neg_eq_div_ae (h : Space μ) :
    realDensity μ (-h) =ᵐ[μ]
      fun x ↦ Real.exp (-‖h‖ ^ 2) / realDensity μ h x := by sorry
