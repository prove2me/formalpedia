-- Prove2me | Theorems.hex_84.hex_c2.Thm_DeGiorgi_smoothCompactSupport_L2_bound_on_bounded_ge_two
-- name    : DeGiorgi.smoothCompactSupport_L2_bound_on_bounded_ge_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:42:17.491204+00:00
-- url     : https://prove2.me/theorems/84c2ccfc-5524-5f79-a45f-84f943882f9f
-- title:
--   De Giorgi: smooth Compact Support L2 bound on bounded ge two
-- statement:
--   The De Giorgi construction uses the smooth Compact Support L2 bound on bounded ge two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L80-L234
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L80-L234

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.smoothCompactSupport_L2_bound_on_bounded_ge_two
    {Ω : Set E} (hd : 2 ≤ d) (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ {u : E → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Ω →
        eLpNorm u 2 (volume.restrict Ω) ≤
          C * eLpNorm (smoothGradNorm u) 2 (volume.restrict Ω) := by sorry
