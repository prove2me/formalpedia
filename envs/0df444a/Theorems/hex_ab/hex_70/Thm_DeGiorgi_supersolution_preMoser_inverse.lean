-- Prove2me | Theorems.hex_ab.hex_70.Thm_DeGiorgi_supersolution_preMoser_inverse
-- name    : DeGiorgi.supersolution_preMoser_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:15:52.050138+00:00
-- url     : https://prove2.me/theorems/ab70636b-e1ef-518c-8e74-b719a26e7177
-- title:
--   De Giorgi: supersolution pre Moser inverse
-- statement:
--   One-step Sobolev gain for positive supersolutions, inverse-power case.
--
--   For `p > 0` and `0 < r < s ≤ 1`, if `u > 0` is a supersolution on `B₁`, then
--   ```
--   ‖u⁻¹‖_{L^{pχ}(Bᵣ)} ≤ C^{1/p} (Λp²/(1+p)² + 1)^{1/p} (s-r)^{-2/p} ‖u⁻¹‖_{Lᵖ(Bₛ)}
--   ```
--   Proof: set up a cutoff `η` with `1_{Bᵣ} ≤ η ≤ 1_{Bₛ}` and `‖∇η‖ ≤ 2/(s-r)`,
--   apply `superPowerCutoff_energy_bound` to get the W^{1,2} energy bound, then
--   apply the Sobolev inequality to `v = η · u^{-p/2}` to obtain the Lᵖ → Lᵖˣ gain.
--   The final step is norm arithmetic converting from L²* to Lᵖˣ.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseOneStep.lean#L31-L277
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseOneStep.lean#L31-L277

import Definitions.hex_ca.hex_bc.Def_DeGiorgi_Supersolutions_InverseEnergy
import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.supersolution_preMoser_inverse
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
