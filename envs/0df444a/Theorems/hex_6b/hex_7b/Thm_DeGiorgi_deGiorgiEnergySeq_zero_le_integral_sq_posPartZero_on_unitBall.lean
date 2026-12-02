-- Prove2me | Theorems.hex_6b.hex_7b.Thm_DeGiorgi_deGiorgiEnergySeq_zero_le_integral_sq_posPartZero_on_unitBall
-- name    : DeGiorgi.deGiorgiEnergySeq_zero_le_integral_sq_posPartZero_on_unitBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:34:43.410079+00:00
-- url     : https://prove2.me/theorems/6b7b3421-a5fc-5188-b686-40219fa7fce9
-- title:
--   De Giorgi: de Giorgi Energy Seq zero le integral sq pos Part Zero on unit Ball
-- statement:
--   The De Giorgi construction uses the de Giorgi Energy Seq zero le integral sq pos Part Zero on unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L174-L230
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L174-L230

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.deGiorgiEnergySeq_zero_le_integral_sq_posPartZero_on_unitBall
    {u : E → ℝ} {x₀ : E} {lamStar : ℝ}
    (hLamStar : 0 < lamStar)
    (hA0Int :
      IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar 0) x| ^ 2)
        (Metric.ball x₀ (deGiorgiRadius 0)) volume)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball x₀ 1) volume) :
    deGiorgiEnergySeq u x₀ lamStar 0 ≤
      ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume := by sorry
