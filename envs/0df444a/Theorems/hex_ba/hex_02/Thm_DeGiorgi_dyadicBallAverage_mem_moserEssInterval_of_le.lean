-- Prove2me | Theorems.hex_ba.hex_02.Thm_DeGiorgi_dyadicBallAverage_mem_moserEssInterval_of_le
-- name    : DeGiorgi.dyadicBallAverage_mem_moserEssInterval_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T01:02:18.201247+00:00
-- url     : https://prove2.me/theorems/ba0272c9-ba89-5465-9861-69613e3ad3fa
-- title:
--   De Giorgi: dyadic Ball Average mem moser Ess Interval of le
-- statement:
--   The De Giorgi construction uses the dyadic Ball Average mem moser Ess Interval of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L72-L132
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L72-L132

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))

theorem DeGiorgi.dyadicBallAverage_mem_moserEssInterval_of_le
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    {n k : ℕ} (hnk : n ≤ k) :
    moserDyadicEssInf u x n ≤ dyadicBallAverage u x (1 / 4 : ℝ) k ∧
      dyadicBallAverage u x (1 / 4 : ℝ) k ≤ moserDyadicEssSup u x n := by sorry
