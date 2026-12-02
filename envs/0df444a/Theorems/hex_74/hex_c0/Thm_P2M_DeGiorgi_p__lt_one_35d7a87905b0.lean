-- Prove2me | Theorems.hex_74.hex_c0.Thm_P2M_DeGiorgi_p__lt_one_35d7a87905b0
-- name    : P2M_DeGiorgi_p__lt_one_35d7a87905b0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:06.21859+00:00
-- url     : https://prove2.me/theorems/74c05ca3-40e2-5ae5-b2ed-e01756adf93d
-- title:
--   P2 M De Giorgi p  lt one 35d7a87905b0: P2 M De Giorgi p  lt one 35d7a87905b0
-- statement:
--   The P2 M De Giorgi p  lt one 35d7a87905b0 construction uses the P2 M De Giorgi p  lt one 35d7a87905b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L183-L193
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L183-L193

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

theorem P2M_DeGiorgi_p__lt_one_35d7a87905b0
    (A : NormalizedEllipticCoeff d (ball (0 : E) 1)) :
    weakHarnackP0 A < 1 := by sorry

alias «DeGiorgi».«p₀_lt_one» := P2M_DeGiorgi_p__lt_one_35d7a87905b0
