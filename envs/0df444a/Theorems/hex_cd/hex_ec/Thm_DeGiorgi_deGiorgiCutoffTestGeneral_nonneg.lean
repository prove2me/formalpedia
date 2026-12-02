-- Prove2me | Theorems.hex_cd.hex_ec.Thm_DeGiorgi_deGiorgiCutoffTestGeneral_nonneg
-- name    : DeGiorgi.deGiorgiCutoffTestGeneral_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:01.465076+00:00
-- url     : https://prove2.me/theorems/cdec856f-d9db-5e4e-9cef-a1dd702d1cd1
-- title:
--   De Giorgi: de Giorgi Cutoff Test General nonneg
-- statement:
--   The De Giorgi construction uses the de Giorgi Cutoff Test General nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L25-L31
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L25-L31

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

theorem DeGiorgi.deGiorgiCutoffTestGeneral_nonneg
    {η u : E → ℝ} {k : ℝ}
    (hη_nonneg : ∀ x, 0 ≤ η x) :
    ∀ x, 0 ≤ deGiorgiCutoffTestGeneral η u k x := by sorry
