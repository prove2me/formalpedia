-- Prove2me | Theorems.hex_9a.hex_4a.Thm_DeGiorgi_ae_eq_zero_of_forall_setIntegral_sq_le_of_tendsto_zero
-- name    : DeGiorgi.ae_eq_zero_of_forall_setIntegral_sq_le_of_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:34:21.600101+00:00
-- url     : https://prove2.me/theorems/9a4addde-35e0-56a7-8c18-6495a2e2594f
-- title:
--   De Giorgi: ae eq zero of forall set Integral sq le of tendsto zero
-- statement:
--   The De Giorgi construction uses the ae eq zero of forall set Integral sq le of tendsto zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L76-L106
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L76-L106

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

theorem DeGiorgi.ae_eq_zero_of_forall_setIntegral_sq_le_of_tendsto_zero
    {f : E → ℝ} {s : Set E} {Y : ℕ → ℝ}
    (hfi : IntegrableOn (fun x => |f x| ^ 2) s volume)
    (hbound : ∀ n, ∫ x in s, |f x| ^ 2 ∂volume ≤ Y n)
    (hY_tendsto : Tendsto Y atTop (nhds 0)) :
    ∀ᵐ x ∂(volume.restrict s), f x = 0 := by sorry
