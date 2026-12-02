-- Prove2me | Theorems.hex_7b.hex_42.Thm_DeGiorgi_superIterNormInv_zero
-- name    : DeGiorgi.superIterNormInv_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:19:49.872304+00:00
-- url     : https://prove2.me/theorems/7b427ee5-f2aa-571e-955d-00ad88f5aaae
-- title:
--   De Giorgi: super Iter Norm Inv zero
-- statement:
--   The De Giorgi construction uses the super Iter Norm Inv zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L437-L441
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L437-L441

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.superIterNormInv_zero
    {u : E → ℝ} {p₀ : ℝ} :
    superIterNormInv (d := d) (u := u) p₀ 0 =
      (∫ x in Metric.ball (0 : E) 1, |(u x)⁻¹| ^ p₀ ∂volume) ^ (1 / p₀) := by sorry
