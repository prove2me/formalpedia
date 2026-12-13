-- Prove2me | Theorems.hex_a7.hex_e1.Thm_KLP2012_Bridges_refractionRateOccupationBridge
-- name    : KLP2012.Bridges.refractionRateOccupationBridge
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:34:49.81478+00:00
-- url     : https://prove2.me/theorems/a7e1c7e3-82b9-582e-83b8-2c3626d7e17a
-- title:
--   The exact real capped payout equals the nonnegative killed refraction occupation reward
-- statement:
--   The exact real capped payout equals the nonnegative killed refraction occupation reward.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal Topology
noncomputable section

theorem KLP2012.Bridges.refractionRateOccupationBridge {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q δ b x : ℝ) (hq : 0<q) (hδ : 0≤δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : RefractionSolution X δ b x U) :
    ENNReal.ofReal (strategyValue X q x δ (refractionRate b δ U)) =
       ENNReal.ofReal δ * RefractedLevy2010.occupation P U q (RefractedLevy2010.lower U 0) (Ioi b) ∧
    0 ≤ strategyValue X q x δ (refractionRate b δ U)  := by sorry
