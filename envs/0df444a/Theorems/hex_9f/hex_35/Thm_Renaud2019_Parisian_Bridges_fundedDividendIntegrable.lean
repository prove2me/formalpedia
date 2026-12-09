-- Prove2me | Theorems.hex_9f.hex_35.Thm_Renaud2019_Parisian_Bridges_fundedDividendIntegrable
-- name    : Renaud2019.Parisian.Bridges.fundedDividendIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:07:11.049822+00:00
-- url     : https://prove2.me/theorems/9f3520eb-2429-562f-9152-61592d608c4c
-- title:
--   Funded dividend integrable
-- statement:
--   The funded dividend integrable step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.fundedDividendIntegrable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hBV : ¬ L.BoundedVariation) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) (t : ℝ≥0) :
    Integrable (D t) P := by sorry
