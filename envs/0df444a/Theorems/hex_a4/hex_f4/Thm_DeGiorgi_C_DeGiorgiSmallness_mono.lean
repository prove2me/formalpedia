-- Prove2me | Theorems.hex_a4.hex_f4.Thm_DeGiorgi_C_DeGiorgiSmallness_mono
-- name    : DeGiorgi.C_DeGiorgiSmallness_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:34:45.87801+00:00
-- url     : https://prove2.me/theorems/a4f4a489-beb6-5b9d-9155-5c69498555a4
-- title:
--   De Giorgi: C De Giorgi Smallness mono
-- statement:
--   The De Giorgi construction uses the C De Giorgi Smallness mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L253-L275
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L253-L275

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

theorem DeGiorgi.C_DeGiorgiSmallness_mono
    {K₁ K₂ : ℝ} (hK₁_nonneg : 0 ≤ K₁) (hK : K₁ ≤ K₂) :
    C_DeGiorgiSmallness d K₁ ≤ C_DeGiorgiSmallness d K₂ := by sorry
