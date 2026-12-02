-- Prove2me | Theorems.hex_82.hex_75.Thm_DeGiorgi_moserClippedPosPartWitness_grad_eq_on_midrange
-- name    : DeGiorgi.moserClippedPosPartWitness_grad_eq_on_midrange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:47.67715+00:00
-- url     : https://prove2.me/theorems/82753a08-9d97-50e0-a7df-e987606b95ce
-- title:
--   De Giorgi: moser Clipped Pos Part Witness grad eq on midrange
-- statement:
--   The De Giorgi construction uses the moser Clipped Pos Part Witness grad eq on midrange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L843-L874
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L843-L874

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserClippedPosPartWitness_grad_eq_on_midrange
    {u : E → ℝ} {s N : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
      0 < u x → u x < N →
        (moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x =
          (hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)).weakGrad x := by sorry
