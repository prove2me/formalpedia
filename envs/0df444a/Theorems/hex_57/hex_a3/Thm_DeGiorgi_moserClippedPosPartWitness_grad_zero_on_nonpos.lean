-- Prove2me | Theorems.hex_57.hex_a3.Thm_DeGiorgi_moserClippedPosPartWitness_grad_zero_on_nonpos
-- name    : DeGiorgi.moserClippedPosPartWitness_grad_zero_on_nonpos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:48.340805+00:00
-- url     : https://prove2.me/theorems/57a30385-3eb8-596f-a668-fa50add24136
-- title:
--   De Giorgi: moser Clipped Pos Part Witness grad zero on nonpos
-- statement:
--   The De Giorgi construction uses the moser Clipped Pos Part Witness grad zero on nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L876-L902
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L876-L902

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserClippedPosPartWitness_grad_zero_on_nonpos
    {u : E → ℝ} {s N : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
      u x ≤ 0 →
        (moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x = 0 := by sorry
