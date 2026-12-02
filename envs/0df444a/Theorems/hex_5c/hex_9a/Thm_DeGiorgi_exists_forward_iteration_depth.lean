-- Prove2me | Theorems.hex_5c.hex_9a.Thm_DeGiorgi_exists_forward_iteration_depth
-- name    : DeGiorgi.exists_forward_iteration_depth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:13:15.671199+00:00
-- url     : https://prove2.me/theorems/5c9a202d-4e45-5a98-a2e7-8fa2041bbb59
-- title:
--   De Giorgi: exists forward iteration depth
-- statement:
--   The De Giorgi construction uses the exists forward iteration depth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Basics.lean#L56-L90
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Basics.lean#L56-L90

import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.exists_forward_iteration_depth
    (hd : 2 < (d : ℝ))
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    ∃ m : ℕ,
      let p₀ := q * (moserChi d)⁻¹ ^ m
      p₀ < p ∧ p ≤ moserChi d * p₀ := by sorry
