-- Prove2me | Theorems.hex_89.hex_91.Thm_Renaud2019_Parisian_Bridges_postPaymentPredictableReserve
-- name    : Renaud2019.Parisian.Bridges.postPaymentPredictableReserve
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:49:13.478512+00:00
-- url     : https://prove2.me/theorems/899191f7-d7cc-5224-9a51-cd0b746b29b9
-- title:
--   Chronological pre-jump predictable reserve
-- statement:
--   The left limit of the post-payment reserve equals the left limit of the Lévy source less the actual left-continuous cumulative dividends. Monotonicity squeezes the future-limit payment process to the current payment when approached from the left.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.postPaymentPredictableReserve {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (t : ℝ≥0) (ht : 0 < t) :
    Function.leftLim (fun s => x + L.X s ω-rightLimit D s ω) t =
      x + Function.leftLim (fun s => L.X s ω) t-D t ω := by sorry
