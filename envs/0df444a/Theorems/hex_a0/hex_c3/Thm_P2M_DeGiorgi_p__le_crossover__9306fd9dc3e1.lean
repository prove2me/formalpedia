-- Prove2me | Theorems.hex_a0.hex_c3.Thm_P2M_DeGiorgi_p__le_crossover__9306fd9dc3e1
-- name    : P2M_DeGiorgi_p__le_crossover__9306fd9dc3e1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:09.368952+00:00
-- url     : https://prove2.me/theorems/a0c3a0bd-4ec1-54c1-9825-cda97d792170
-- title:
--   P2 M De Giorgi p  le crossover  9306fd9dc3e1: P2 M De Giorgi p  le crossover  9306fd9dc3e1
-- statement:
--   The P2 M De Giorgi p  le crossover  9306fd9dc3e1 construction uses the P2 M De Giorgi p  le crossover  9306fd9dc3e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L195-L205
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L195-L205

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

theorem P2M_DeGiorgi_p__le_crossover__9306fd9dc3e1
    (A : NormalizedEllipticCoeff d (ball (0 : E) 1)) :
    weakHarnackP0 A ≤ c_crossover' d := by sorry

alias «DeGiorgi».«p₀_le_crossover'» := P2M_DeGiorgi_p__le_crossover__9306fd9dc3e1
