-- Prove2me | Theorems.hex_bf.hex_20.Thm_DeGiorgi_weak_harnack_stage_one_inverse
-- name    : DeGiorgi.weak_harnack_stage_one_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:22:04.443541+00:00
-- url     : https://prove2.me/theorems/bf20fc15-b0b4-544e-8da8-c49d3a1a0248
-- title:
--   De Giorgi: weak harnack stage one inverse
-- statement:
--   First stage of weak Harnack: inverse-power iteration for positive
--   supersolutions.
--
--   For `u > 0` a supersolution on `B₁` and every `p₀ > 0`:
--   ```
--   (Λ p₀² + 1)^{-d/2} · (∫_{B₁} |u⁻¹|^{p₀})⁻¹ ≤ C · (inf_{B_{1/2}} u)^{p₀}
--   ```
--   Proof: the Moser iteration (Steps 1-2 above) gives an a.e. `L^∞` bound on
--   `u⁻¹` over `B_{1/2}`. Since `u > 0` pointwise, this converts to a lower
--   bound on `inf u`, which we rearrange to get the stated inequality.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/StageOne.lean#L35-L172
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/StageOne.lean#L35-L172

import Definitions.hex_eb.hex_eb.Def_DeGiorgi_Supersolutions_ForwardIteration
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
import Definitions.hex_71.hex_09.Def_DeGiorgi_Supersolutions_StageOne
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 5000000

theorem DeGiorgi.weak_harnack_stage_one_inverse
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u) :
    (A.1.Λ * p₀ ^ 2 + 1) ^ (-(d : ℝ) / 2) *
        (∫ x in Metric.ball (0 : E) 1, |(u x)⁻¹| ^ p₀ ∂volume)⁻¹ ≤
      C_weakHarnack0 d *
        (essInf u μhalf) ^ p₀ := by sorry
