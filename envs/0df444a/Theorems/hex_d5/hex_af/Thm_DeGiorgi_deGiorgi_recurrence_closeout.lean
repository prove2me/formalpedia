-- Prove2me | Theorems.hex_d5.hex_af.Thm_DeGiorgi_deGiorgi_recurrence_closeout
-- name    : DeGiorgi.deGiorgi_recurrence_closeout
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:18.920774+00:00
-- url     : https://prove2.me/theorems/d5aff374-b8f2-500c-b1ec-500d7cb71e61
-- title:
--   De Giorgi: de Giorgi recurrence closeout
-- statement:
--   The De Giorgi construction uses the de Giorgi recurrence closeout property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Recurrence.lean#L17-L173
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Recurrence.lean#L17-L173

import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi

theorem DeGiorgi.deGiorgi_recurrence_closeout
    {Y : ℕ → ℝ} {C_rec B α : ℝ}
    (hC : 0 < C_rec) (hB : 1 < B) (hα : 0 < α)
    (hY_nonneg : ∀ n, 0 ≤ Y n)
    (h_rec : ∀ n, Y (n + 1) ≤ C_rec * B ^ n * Y n ^ (1 + α))
    (h_small : Y 0 ≤ C_rec ^ (-(1 : ℝ) / α) * B ^ (-(1 : ℝ) / α ^ 2)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, Y n < ε := by sorry
