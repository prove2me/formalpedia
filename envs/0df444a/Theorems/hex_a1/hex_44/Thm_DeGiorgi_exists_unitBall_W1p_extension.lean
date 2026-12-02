-- Prove2me | Theorems.hex_a1.hex_44.Thm_DeGiorgi_exists_unitBall_W1p_extension
-- name    : DeGiorgi.exists_unitBall_W1p_extension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:31:38.926135+00:00
-- url     : https://prove2.me/theorems/a144b200-b186-58c9-a5c4-9d69e5de84e9
-- title:
--   De Giorgi: exists unit Ball W1p extension
-- statement:
--   The De Giorgi construction uses the exists unit Ball W1p extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtensionEstimates.lean#L893-L922
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtensionEstimates.lean#L893-L922

import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
import Definitions.hex_f3.hex_4f.Def_DeGiorgi_BallExtensionEstimates
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.exists_unitBall_W1p_extension
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ hwExt : MemW1pWitness (ENNReal.ofReal p) (unitBallExtension (d := d) u) Set.univ,
      HasCompactSupport (unitBallExtension (d := d) u) ∧
      (∀ x ∈ Metric.ball (0 : E) 1, unitBallExtension (d := d) u x = u x) ∧
      (∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume)
        ≤ C_unitBallExtensionFun d *
          ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume ∧
      (∫⁻ x, (ENNReal.ofReal ‖hwExt.weakGrad x‖) ^ p ∂volume)
        ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) +
          C_unitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) := by sorry
