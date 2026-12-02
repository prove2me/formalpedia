-- Prove2me | Theorems.hex_84.hex_1c.Thm_DeGiorgi_C_DeGiorgi_subsolution_le_normalized
-- name    : DeGiorgi.C_DeGiorgi_subsolution_le_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:35:15.981385+00:00
-- url     : https://prove2.me/theorems/841c7c85-2754-5075-bbed-64fef15d41da
-- title:
--   De Giorgi: C De Giorgi subsolution le normalized
-- statement:
--   The De Giorgi construction uses the C De Giorgi subsolution le normalized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1305-L1344
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1305-L1344

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.C_DeGiorgi_subsolution_le_normalized
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    C_DeGiorgi_subsolution d A.1 ≤
      C_DeGiorgi_subsolution_normalized d * A.1.Λ ^ ((d : ℝ) / 4) := by sorry
