-- Prove2me | Theorems.hex_4d.hex_89.Thm_DeGiorgi_deGiorgi_preiter_to_recurrence
-- name    : DeGiorgi.deGiorgi_preiter_to_recurrence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:45.588961+00:00
-- url     : https://prove2.me/theorems/4d890529-d977-5763-94dd-2437c187f231
-- title:
--   De Giorgi: de Giorgi preiter to recurrence
-- statement:
--   Rewrite the one-step estimate on canonical radii and levels into the
--   standard nonlinear recurrence.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Recurrence.lean#L229-L325
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Recurrence.lean#L229-L325

import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi

theorem DeGiorgi.deGiorgi_preiter_to_recurrence
    {Aseq : ℕ → ℝ} {d : ℕ}
    {K lamStar : ℝ} (hLamStar : 0 < lamStar)
    (hpre :
      ∀ n,
        Aseq (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          Aseq n ^ (1 + 2 / (d : ℝ))) :
    ∀ n,
      Aseq (n + 1) ≤
        deGiorgiRecurrenceCoeff d K lamStar *
          deGiorgiRecurrenceBase d ^ n *
          Aseq n ^ (1 + 2 / (d : ℝ)) := by sorry
