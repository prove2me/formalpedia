-- Prove2me | Theorems.hex_cb.hex_69.Thm_Malliavin_CameronMartin_measurable_densityExponent
-- name    : Malliavin.CameronMartin.measurable_densityExponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:45:40.75353+00:00
-- url     : https://prove2.me/theorems/cb695099-90e3-44e6-afcb-4cb0c510f9bd
-- title:
--   Cameron Martin: measurable density Exponent
-- statement:
--   The canonical representative of the density exponent is measurable.
--
--   Source: https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CameronMartinTheorem.lean#L80-L82
-- source:
--   https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CameronMartinTheorem.lean#L80-L82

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

theorem Malliavin.CameronMartin.measurable_densityExponent (h : Space μ) :
    Measurable (densityExponent μ h) := by sorry
