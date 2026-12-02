-- Prove2me | Theorems.hex_c3.hex_5c.Thm_DeGiorgi_C_DeGiorgiSmallness_mul_right
-- name    : DeGiorgi.C_DeGiorgiSmallness_mul_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:34:57.296804+00:00
-- url     : https://prove2.me/theorems/c35cac0d-10e1-5428-bc22-562593f2ad99
-- title:
--   De Giorgi: C De Giorgi Smallness mul right
-- statement:
--   The De Giorgi construction uses the C De Giorgi Smallness mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L278-L301
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L278-L301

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

theorem DeGiorgi.C_DeGiorgiSmallness_mul_right
    {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) :
    C_DeGiorgiSmallness d (K * t) =
      C_DeGiorgiSmallness d K * t ^ ((d : ℝ) / 4) := by sorry
