-- Prove2me | Theorems.hex_6a.hex_c3.Thm_DeGiorgi_supersolution_geometric_majorant_inv
-- name    : DeGiorgi.supersolution_geometric_majorant_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:19:41.662252+00:00
-- url     : https://prove2.me/theorems/6ac33dd3-95a4-5f47-b8d0-ed8d617aaac8
-- title:
--   De Giorgi: supersolution geometric majorant inv
-- statement:
--   The De Giorgi construction uses the supersolution geometric majorant inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L203-L417
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L203-L417

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.supersolution_geometric_majorant_inv
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) :
    ∏ i ∈ Finset.range n, superStepConstInv (d := d) A p₀ i ≤
      (C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2)) ^
        (1 / p₀) := by sorry
