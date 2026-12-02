-- Prove2me | Theorems.hex_50.hex_74.Thm_DeGiorgi_weak_harnack
-- name    : DeGiorgi.weak_harnack
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:40.48991+00:00
-- url     : https://prove2.me/theorems/5074c7c5-5d4e-5578-8a65-382c8442b101
-- title:
--   De Giorgi: weak harnack
-- statement:
--   **Weak Harnack inequality** for positive supersolutions on `B₁`.
--
--   For `u > 0` with `-∇·(A∇u) ≥ 0` on `B₁`, and `0 < q < 1`:
--   ```
--   ‖u‖_{L^{q*}(B_{1/4})} ≤ (C(d)/(1-q)^{d/c'})^{Λ^{1/2}} · essInf_{B_{1/4}} u
--   ```
--
--   The estimate is stated on `B_{1/4}`, the ball naturally produced by the
--   forward and inverse Moser steps together with the crossover estimate.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L1783-L1876
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L1783-L1876

import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_03.hex_73.Def_DeGiorgi_Crossover
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 755000

theorem DeGiorgi.weak_harnack
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (ball (0 : E) 1))
    {u : E → ℝ} {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hu_pos : ∀ x ∈ ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u) :
    (∫ x in ball (0 : E) (1 / 4 : ℝ),
        |u x| ^ (q * (d : ℝ) / ((d : ℝ) - 2)) ∂volume) ^
          (((d : ℝ) - 2) / (q * (d : ℝ))) ≤
      (C_weakHarnack d hd / (1 - q) ^ (weak_harnack_decay_exp d)) ^
        (A.1.Λ ^ ((1 : ℝ) / 2)) *
        essInf u (volume.restrict (ball (0 : E) (1 / 4 : ℝ))) := by sorry
