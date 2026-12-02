-- Prove2me | Theorems.hex_63.hex_3f.Thm_DeGiorgi_weak_harnack_chain
-- name    : DeGiorgi.weak_harnack_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:39.720157+00:00
-- url     : https://prove2.me/theorems/633f9fe2-0e5b-596c-990f-4c67e31db7a9
-- title:
--   De Giorgi: weak harnack chain
-- statement:
--   **Three-stage chain** at the `p₀`-power level, on `B_{1/4}`.
--
--   Uses the un-powered constant `C_chain` (not `C_weakHarnack`). The `1/c'`
--   power is introduced when raising to `1/p₀` in `weak_harnack`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L1505-L1750
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L1505-L1750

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

theorem DeGiorgi.weak_harnack_chain
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (ball (0 : E) 1))
    {u : E → ℝ} {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1)
    (hu_pos : ∀ x ∈ ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u) :
    let p₀ := weakHarnackP0 A
    (∫ x in ball (0 : E) (1 / 4 : ℝ),
        |u x| ^ (q * (d : ℝ) / ((d : ℝ) - 2)) ∂volume) ^
          (p₀ * (((d : ℝ) - 2) / (q * (d : ℝ)))) ≤
      C_chain (d := d) hd / (1 - q) ^ ((d : ℝ) * moserChi d) *
        (essInf u (volume.restrict (ball (0 : E) (1 / 4 : ℝ)))) ^ p₀ := by sorry
