-- Prove2me | Theorems.hex_b0.hex_c7.Thm_DeGiorgi_K_DeGiorgi_subsolution_normalized_pos
-- name    : DeGiorgi.K_DeGiorgi_subsolution_normalized_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:35:15.44054+00:00
-- url     : https://prove2.me/theorems/b0c79fae-587a-5729-a1c8-bbd989411f33
-- title:
--   De Giorgi: K De Giorgi subsolution normalized pos
-- statement:
--   The De Giorgi construction uses the K De Giorgi subsolution normalized pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1296-L1299
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1296-L1299

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.K_DeGiorgi_subsolution_normalized_pos :
    0 < K_DeGiorgi_subsolution_normalized d := by sorry
