-- Prove2me | Theorems.hex_cf.hex_04.Thm_DeGiorgi_deGiorgiRadius_gt_half
-- name    : DeGiorgi.deGiorgiRadius_gt_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:34:22.220062+00:00
-- url     : https://prove2.me/theorems/cf04735b-f0b3-58c2-9537-95eadb122f75
-- title:
--   De Giorgi: de Giorgi Radius gt half
-- statement:
--   The De Giorgi construction uses the de Giorgi Radius gt half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L33-L36
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L33-L36

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.deGiorgiRadius_gt_half (n : ℕ) : (1 / 2 : ℝ) < deGiorgiRadius n := by sorry
