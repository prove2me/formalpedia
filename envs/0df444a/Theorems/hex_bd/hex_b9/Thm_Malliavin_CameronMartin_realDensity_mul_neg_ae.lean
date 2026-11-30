-- Prove2me | Theorems.hex_bd.hex_b9.Thm_Malliavin_CameronMartin_realDensity_mul_neg_ae
-- name    : Malliavin.CameronMartin.realDensity_mul_neg_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:43:47.086484+00:00
-- url     : https://prove2.me/theorems/bdb96144-a821-5d97-a958-e7e17745c48e
-- title:
--   Cameron Martin: real Density mul neg ae
-- statement:
--   The product of the real densities at opposite shifts is constant almost everywhere.
--
--   Source: https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CameronMartinTheorem.lean#L158-L166
-- source:
--   https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CameronMartinTheorem.lean#L158-L166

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

theorem Malliavin.CameronMartin.realDensity_mul_neg_ae (h : Space μ) :
    (fun x ↦ realDensity μ h x * realDensity μ (-h) x) =ᵐ[μ]
      fun _ ↦ Real.exp (-‖h‖ ^ 2) := by sorry
