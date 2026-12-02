-- Prove2me | Theorems.hex_cb.hex_dd.Thm_DeGiorgi_superPowerCutoffFwd_memW1p_energy_of_supersolution_core
-- name    : DeGiorgi.superPowerCutoffFwd_memW1p_energy_of_supersolution_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:15:32.412357+00:00
-- url     : https://prove2.me/theorems/cbddd2a3-c082-5a45-a0b8-e011d9e4d37c
-- title:
--   De Giorgi: super Power Cutoff Fwd mem W1p energy of supersolution core
-- statement:
--   The De Giorgi construction uses the super Power Cutoff Fwd mem W1p energy of supersolution core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Energy.lean#L644-L1540
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Energy.lean#L644-L1540

import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
import Definitions.hex_c1.hex_89.Def_DeGiorgi_Supersolutions_ForwardIteration_Energy
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 1000000
set_option maxHeartbeats 1000000

theorem DeGiorgi.superPowerCutoffFwd_memW1p_energy_of_supersolution_core
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |u x| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ hwv : MemW1pWitness 2 (superPowerCutoffFwd (d := d) η u p) (Metric.ball (0 : E) s),
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s, |u x| ^ p ∂volume := by sorry
