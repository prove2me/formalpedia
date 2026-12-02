-- Prove2me | Theorems.hex_a1.hex_14.Thm_DeGiorgi_deGiorgi_norm_fderivVec_eq_norm_fderiv
-- name    : DeGiorgi.deGiorgi_norm_fderivVec_eq_norm_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:23.510782+00:00
-- url     : https://prove2.me/theorems/a11415e1-a5d7-595f-8b94-d9c856e885a4
-- title:
--   De Giorgi: de Giorgi norm fderiv Vec eq norm fderiv
-- statement:
--   The De Giorgi construction uses the de Giorgi norm fderiv Vec eq norm fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L59-L63
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L59-L63

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.deGiorgi_norm_fderivVec_eq_norm_fderiv
    {η : E → ℝ} {x : E} :
    ‖deGiorgiFderivVec η x‖ = ‖fderiv ℝ η x‖ := by sorry
