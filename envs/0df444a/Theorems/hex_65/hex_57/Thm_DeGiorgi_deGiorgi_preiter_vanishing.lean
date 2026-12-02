-- Prove2me | Theorems.hex_65.hex_57.Thm_DeGiorgi_deGiorgi_preiter_vanishing
-- name    : DeGiorgi.deGiorgi_preiter_vanishing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:25:42.151071+00:00
-- url     : https://prove2.me/theorems/65577ad9-c233-51f5-b8c1-7a74f9380557
-- title:
--   De Giorgi: de Giorgi preiter vanishing
-- statement:
--   The canonical De Giorgi recurrence tends to zero under the standard
--   smallness threshold. This is the non-PDE closeout for the De Giorgi
--   iteration.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Recurrence.lean#L330-L366
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Recurrence.lean#L330-L366

import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi

theorem DeGiorgi.deGiorgi_preiter_vanishing
    {Aseq : ℕ → ℝ} {d : ℕ}
    (hd : 2 < (d : ℝ))
    {K lamStar : ℝ} (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hA_nonneg : ∀ n, 0 ≤ Aseq n)
    (hpre :
      ∀ n,
        Aseq (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          Aseq n ^ (1 + 2 / (d : ℝ)))
    (hsmall :
      Aseq 0 ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) :
    Tendsto Aseq atTop (nhds 0) := by sorry
