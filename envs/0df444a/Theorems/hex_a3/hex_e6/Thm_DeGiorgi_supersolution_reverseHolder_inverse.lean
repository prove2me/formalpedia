-- Prove2me | Theorems.hex_a3.hex_e6.Thm_DeGiorgi_supersolution_reverseHolder_inverse
-- name    : DeGiorgi.supersolution_reverseHolder_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:17:18.503633+00:00
-- url     : https://prove2.me/theorems/a3e6c44e-221d-591d-b77e-2acf32359c46
-- title:
--   De Giorgi: supersolution reverse Holder inverse
-- statement:
--   One-step inverse-power reverse-Holder estimate for positive supersolutions.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseOneStep.lean#L280-L299
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseOneStep.lean#L280-L299

import Definitions.hex_ca.hex_bc.Def_DeGiorgi_Supersolutions_InverseEnergy
import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.supersolution_reverseHolder_inverse
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p r s : ℝ}
    (hp : 0 < p)
    (hr : 0 < r) (hrs : r < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |(u x)⁻¹| ^ p)
        (Metric.ball (0 : E) s) volume) :
    IntegrableOn (fun x => |(u x)⁻¹| ^ (moserChi d * p))
        (Metric.ball (0 : E) r) volume ∧
      (∫ x in Metric.ball (0 : E) r,
          |(u x)⁻¹| ^ (moserChi d * p) ∂volume) ^
          (1 / (moserChi d * p)) ≤
        ((C_MoserAnchor d / (s - r) ^ 2) *
            (A.1.Λ * (p / (1 + p)) ^ 2 + 1)) ^ (1 / p) *
          (∫ x in Metric.ball (0 : E) s, |(u x)⁻¹| ^ p ∂volume) ^ (1 / p) := by sorry
