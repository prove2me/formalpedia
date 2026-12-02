-- Prove2me | Theorems.hex_81.hex_3d.Thm_DeGiorgi_deGiorgiFderivVec_apply
-- name    : DeGiorgi.deGiorgiFderivVec_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:03.33947+00:00
-- url     : https://prove2.me/theorems/813dc045-2b6d-592d-bdfb-77f43e75d88f
-- title:
--   De Giorgi: de Giorgi Fderiv Vec apply
-- statement:
--   The De Giorgi construction uses the de Giorgi Fderiv Vec apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L38-L48
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L38-L48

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

theorem DeGiorgi.deGiorgiFderivVec_apply
    {η : E → ℝ} {x : E} (i : Fin d) :
    deGiorgiFderivVec η x i = (fderiv ℝ η x) (EuclideanSpace.single i 1) := by sorry
