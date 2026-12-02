-- Prove2me | Theorems.hex_95.hex_33.Thm_DeGiorgi_superStepConstInv_le
-- name    : DeGiorgi.superStepConstInv_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:19:49.954175+00:00
-- url     : https://prove2.me/theorems/95338f0a-5fa3-516f-b415-d4098c869794
-- title:
--   De Giorgi: super Step Const Inv le
-- statement:
--   Each inverse-power step constant is bounded by a simpler expression.
--
--   The key simplification: `pₙ/(1+pₙ) ≤ pₙ` (since pₙ > 0), and
--   `gap_n = 2^{-(n+2)}`, so `1/gap_n² = 4^{n+2} = 16 · 4^n`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L137-L201
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L137-L201

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.superStepConstInv_le
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {p₀ : ℝ} (hp₀ : 0 < p₀) (i : ℕ) :
    superStepConstInv (d := d) A p₀ i ≤
      (16 * C_MoserAnchor d * (A.1.Λ * p₀ ^ 2 + 1) *
        (4 * moserChi d ^ 2) ^ i) ^
        (1 / moserExponentSeq d p₀ i) := by sorry
