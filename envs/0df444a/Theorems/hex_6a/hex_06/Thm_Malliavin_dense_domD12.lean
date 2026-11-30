-- Prove2me | Theorems.hex_6a.hex_06.Thm_Malliavin_dense_domD12
-- name    : Malliavin.dense_domD12
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:06:41.080862+00:00
-- url     : https://prove2.me/theorems/6a06e60f-25ad-4e0c-94a5-e8253a0498ae
-- title:
--   Malliavin: dense dom D12
-- statement:
--   The Sobolev domain `𝔻₁,₂` is dense in `L²(μ)`.
--
--   Source: https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/MalliavinDerivative.lean#L991-L994
-- source:
--   https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/MalliavinDerivative.lean#L991-L994

import Definitions.hex_cf.hex_aa.Def_Malliavin_CameronMartinTheorem
import Definitions.hex_5f.hex_10.Def_Malliavin_MalliavinDerivative
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
universe u_1 u_2 u_3 u_4 u_5
open Malliavin
open CameronMartin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  (μ : Measure W) [IsGaussian μ]

theorem Malliavin.dense_domD12 : Dense (domD12 μ) := by sorry
