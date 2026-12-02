-- Prove2me | Theorems.hex_c4.hex_4e.Thm_DeGiorgi_moser_aestronglyMeasurable_matMulE
-- name    : DeGiorgi.moser_aestronglyMeasurable_matMulE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:13.059458+00:00
-- url     : https://prove2.me/theorems/c44e43b5-ff63-5b28-a426-9b910d42a092
-- title:
--   De Giorgi: moser aestrongly Measurable mat Mul E
-- statement:
--   The De Giorgi construction uses the moser aestrongly Measurable mat Mul E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L69-L99
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L69-L99

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moser_aestronglyMeasurable_matMulE
    {Ω : Set E}
    (A : EllipticCoeff d Ω)
    {G : E → E}
    (hG : AEStronglyMeasurable G (volume.restrict Ω)) :
    AEStronglyMeasurable (fun x => matMulE (A.a x) (G x)) (volume.restrict Ω) := by sorry
