-- Prove2me | Theorems.hex_c2.hex_49.Thm_DeGiorgi_positivePartSub_antitone
-- name    : DeGiorgi.positivePartSub_antitone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:34:22.392953+00:00
-- url     : https://prove2.me/theorems/c249bf29-cf5e-51a2-9d9c-aacf61fb9655
-- title:
--   De Giorgi: positive Part Sub antitone
-- statement:
--   The De Giorgi construction uses the positive Part Sub antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L52-L56
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L52-L56

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.positivePartSub_antitone
    {u : E → ℝ} {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) (x : E) :
    positivePartSub u k₂ x ≤ positivePartSub u k₁ x := by sorry
