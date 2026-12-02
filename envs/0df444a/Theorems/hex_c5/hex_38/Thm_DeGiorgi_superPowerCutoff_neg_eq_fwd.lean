-- Prove2me | Theorems.hex_c5.hex_38.Thm_DeGiorgi_superPowerCutoff_neg_eq_fwd
-- name    : DeGiorgi.superPowerCutoff_neg_eq_fwd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:13:10.053462+00:00
-- url     : https://prove2.me/theorems/c5389b81-30be-5eb8-bbf5-45ea6bc6ddc7
-- title:
--   De Giorgi: super Power Cutoff neg eq fwd
-- statement:
--   The De Giorgi construction uses the super Power Cutoff neg eq fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Basics.lean#L35-L54
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Basics.lean#L35-L54

import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
omit [NeZero d]

theorem DeGiorgi.superPowerCutoff_neg_eq_fwd
    {u η : E → ℝ} {p : ℝ}
    (hu_pos : ∀ x, 0 < u x) :
    superPowerCutoff (d := d) η u (-p) = superPowerCutoffFwd (d := d) η u p := by sorry
