-- Prove2me | Theorems.hex_9f.hex_62.Thm_DeGiorgi_weak_harnack_stage_one_forward
-- name    : DeGiorgi.weak_harnack_stage_one_forward
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:21:59.035472+00:00
-- url     : https://prove2.me/theorems/9f628dde-ae12-543e-9c5a-6156b26982dc
-- title:
--   De Giorgi: weak harnack stage one forward
-- statement:
--   Second stage of weak Harnack: forward low-power iteration for positive
--   supersolutions.
--
--   For `u > 0` a supersolution on `B₁` and `0 < p < q < 1`:
--   ```
--   ‖u‖_{L^{qd/(d-2)}(B_{1/2})}^p ≤
--     C_fwd(d) (Λp²/(1-q)² + 1)^{dχ/2} ‖u‖_{Lᵖ(B₁)}^p
--   ```
--   The theorem is stated for arbitrary `0 < p < q < 1`, with the nonlinear factor
--   raised to `dχ/2`.
--
--   Proof: choose `m` large enough that `p₀ = q χ^{-m} ≤ p`, then apply the
--   finite forward iteration to get `‖u‖_{L^{qχ}(B_{r_{m+1}})} ≤ C · ‖u‖_{L^{p₀}(B₁)}`,
--   use `B_{1/2} ⊂ B_{r_{m+1}}` and `p₀ ≤ p` to convert, raise to the `p`-th power,
--   and apply the geometric majorant bound.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/StageOne.lean#L498-L632
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/StageOne.lean#L498-L632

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

theorem DeGiorgi.weak_harnack_stage_one_forward
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hpq : p < q) (hq1 : q < 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u) :
    (∫ x in Metric.ball (0 : E) (1 / 2 : ℝ),
        |u x| ^ (q * (d : ℝ) / ((d : ℝ) - 2)) ∂volume) ^
          (p * (((d : ℝ) - 2) / (q * (d : ℝ)))) ≤
      C_weakHarnack0Forward (d := d) hd *
        (A.1.Λ * p ^ 2 / (1 - q) ^ 2 + 1) ^ (((d : ℝ) * moserChi d) / 2) *
        ∫ x in Metric.ball (0 : E) 1, |u x| ^ p ∂volume := by sorry
