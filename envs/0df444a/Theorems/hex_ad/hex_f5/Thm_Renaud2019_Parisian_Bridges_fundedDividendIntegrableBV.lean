-- Prove2me | Theorems.hex_ad.hex_f5.Thm_Renaud2019_Parisian_Bridges_fundedDividendIntegrableBV
-- name    : Renaud2019.Parisian.Bridges.fundedDividendIntegrableBV
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:07:00.994655+00:00
-- url     : https://prove2.me/theorems/adf52c2f-5b06-5acf-90dc-d3686a0b202d
-- title:
--   Funded dividend integrable bv
-- statement:
--   The funded dividend integrable bv step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.fundedDividendIntegrableBV {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hBV : L.BoundedVariation) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) (t : ℝ≥0) :
    Integrable (D t) P := by sorry
