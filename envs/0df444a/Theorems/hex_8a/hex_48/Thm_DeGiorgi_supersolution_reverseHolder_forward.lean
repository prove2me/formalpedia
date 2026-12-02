-- Prove2me | Theorems.hex_8a.hex_48.Thm_DeGiorgi_supersolution_reverseHolder_forward
-- name    : DeGiorgi.supersolution_reverseHolder_forward
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:18:15.381774+00:00
-- url     : https://prove2.me/theorems/8a482eab-3ea3-506a-bb15-47c40830b98d
-- title:
--   De Giorgi: supersolution reverse Holder forward
-- statement:
--   One-step forward reverse-Holder estimate for positive supersolutions.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/OneStep.lean#L259-L278
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/OneStep.lean#L259-L278

import Definitions.hex_c1.hex_89.Def_DeGiorgi_Supersolutions_ForwardIteration_Energy
import Definitions.hex_2e.hex_b6.Def_DeGiorgi_Supersolutions_ForwardIteration_OneStep
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.supersolution_reverseHolder_forward
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p r s : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hr : 0 < r) (hrs : r < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |u x| ^ p)
        (Metric.ball (0 : E) s) volume) :
    IntegrableOn (fun x => |u x| ^ (moserChi d * p))
        (Metric.ball (0 : E) r) volume ∧
      (∫ x in Metric.ball (0 : E) r,
          |u x| ^ (moserChi d * p) ∂volume) ^
          (1 / (moserChi d * p)) ≤
        ((C_MoserAnchor d / (s - r) ^ 2) *
            (A.1.Λ * (p / (1 - p)) ^ 2 + 1)) ^ (1 / p) *
          (∫ x in Metric.ball (0 : E) s, |u x| ^ p ∂volume) ^ (1 / p) := by sorry
