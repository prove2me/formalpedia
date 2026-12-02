-- Prove2me | Theorems.hex_aa.hex_99.Thm_DeGiorgi_superPowerCutoffFwd_energy_bound_reg
-- name    : DeGiorgi.superPowerCutoffFwd_energy_bound_reg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:15:30.788158+00:00
-- url     : https://prove2.me/theorems/aa994c6d-8e08-580d-9baa-b184ac1b3235
-- title:
--   De Giorgi: super Power Cutoff Fwd energy bound reg
-- statement:
--   The De Giorgi construction uses the super Power Cutoff Fwd energy bound reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Energy.lean#L23-L575
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Energy.lean#L23-L575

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

theorem DeGiorgi.superPowerCutoffFwd_energy_bound_reg
    (_hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη ε : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hε : 0 < ε)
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
    ∃ hwv : MemW1pWitness 2
        (superExactPowerCutoff η u ε (p / 2)) (Metric.ball (0 : E) s),
      MemW01p 2 (superExactPowerCutoff η u ε (p / 2)) (Metric.ball (0 : E) s) ∧
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s,
            superExactShiftPow ε p (u x) ∂volume := by sorry
