-- Prove2me | Theorems.hex_86.hex_92.Thm_DeGiorgi_moser_step_majorant_le
-- name    : DeGiorgi.moser_step_majorant_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:53:30.836348+00:00
-- url     : https://prove2.me/theorems/86921773-f29d-5385-8c3f-933a3a8b6145
-- title:
--   De Giorgi: moser step majorant le
-- statement:
--   The De Giorgi construction uses the moser step majorant le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L114-L307
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L114-L307

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moser_step_majorant_le
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀) (n : ℕ) :
    (((C_MoserAnchor d / (moserRadius n - moserRadius (n + 1)) ^ 2) *
        (A.1.Λ *
            (moserExponentSeq d p₀ n / (moserExponentSeq d p₀ n - 1)) ^ 2 + 1)) ^
        (1 / moserExponentSeq d p₀ n)) *
      moserIterMajorant (d := d) A (u := u) p₀ n ≤
      moserIterMajorant (d := d) A (u := u) p₀ (n + 1) := by sorry
