-- Prove2me | Theorems.hex_a7.hex_99.Thm_DeGiorgi_deGiorgiRadius_gap
-- name    : DeGiorgi.deGiorgiRadius_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:37.513503+00:00
-- url     : https://prove2.me/theorems/a799ff9a-66b8-5944-a335-77440a4ce63e
-- title:
--   De Giorgi: de Giorgi Radius gap
-- statement:
--   The De Giorgi construction uses the de Giorgi Radius gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Recurrence.lean#L205-L215
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Recurrence.lean#L205-L215

import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi

theorem DeGiorgi.deGiorgiRadius_gap (n : ℕ) :
    deGiorgiRadius n - deGiorgiRadius (n + 1) = (1 / 2 : ℝ) ^ (n + 3) := by sorry
