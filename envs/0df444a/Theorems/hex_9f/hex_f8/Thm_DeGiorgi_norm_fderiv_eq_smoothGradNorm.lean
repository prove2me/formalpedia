-- Prove2me | Theorems.hex_9f.hex_f8.Thm_DeGiorgi_norm_fderiv_eq_smoothGradNorm
-- name    : DeGiorgi.norm_fderiv_eq_smoothGradNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:41:45.465535+00:00
-- url     : https://prove2.me/theorems/9ff806f6-50f4-5f2f-bcd5-40d56ab2158a
-- title:
--   De Giorgi: norm fderiv eq smooth Grad Norm
-- statement:
--   The De Giorgi construction uses the norm fderiv eq smooth Grad Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L30-L57
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L30-L57

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.norm_fderiv_eq_smoothGradNorm
    {u : E → ℝ} {x : E} :
    ‖fderiv ℝ u x‖ = smoothGradNorm u x := by sorry
