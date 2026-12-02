-- Prove2me | Theorems.hex_4c.hex_57.Thm_P2M_DeGiorgi_c_crossover__pos_46ce3ace84fa
-- name    : P2M_DeGiorgi_c_crossover__pos_46ce3ace84fa
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:08.089591+00:00
-- url     : https://prove2.me/theorems/4c573c66-a101-5040-bd56-75fb20320b85
-- title:
--   P2 M De Giorgi c crossover  pos 46ce3ace84fa: P2 M De Giorgi c crossover  pos 46ce3ace84fa
-- statement:
--   The P2 M De Giorgi c crossover  pos 46ce3ace84fa construction uses the P2 M De Giorgi c crossover  pos 46ce3ace84fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L110-L116
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L110-L116

import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_03.hex_73.Def_DeGiorgi_Crossover
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem P2M_DeGiorgi_c_crossover__pos_46ce3ace84fa : 0 < c_crossover' (d := d) := by sorry

alias «DeGiorgi».«c_crossover'_pos» := P2M_DeGiorgi_c_crossover__pos_46ce3ace84fa
