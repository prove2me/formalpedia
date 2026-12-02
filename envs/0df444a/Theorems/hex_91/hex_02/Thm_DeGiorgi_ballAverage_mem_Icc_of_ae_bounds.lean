-- Prove2me | Theorems.hex_91.hex_02.Thm_DeGiorgi_ballAverage_mem_Icc_of_ae_bounds
-- name    : DeGiorgi.ballAverage_mem_Icc_of_ae_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T01:02:11.321367+00:00
-- url     : https://prove2.me/theorems/91027a2d-5b51-59cf-9ecf-e569753bfe7c
-- title:
--   De Giorgi: ball Average mem Icc of ae bounds
-- statement:
--   The De Giorgi construction uses the ball Average mem Icc of ae bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L34-L50
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L34-L50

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
omit [NeZero d]

theorem DeGiorgi.ballAverage_mem_Icc_of_ae_bounds
    {u : E → ℝ} {c : E} {r m M : ℝ}
    (hr : 0 < r)
    (hu_int : IntegrableOn u (Metric.ball c r) volume)
    (hm : ∀ᵐ z ∂ ballMeasure c r, m ≤ u z)
    (hM : ∀ᵐ z ∂ ballMeasure c r, u z ≤ M) :
    m ≤ ⨍ z in Metric.ball c r, u z ∂volume ∧
      ⨍ z in Metric.ball c r, u z ∂volume ≤ M := by sorry
