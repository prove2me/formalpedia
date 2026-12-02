-- Prove2me | Theorems.hex_d3.hex_82.Thm_P2M_DeGiorgi_one_le___of_normalized_eef7dfa1951c
-- name    : P2M_DeGiorgi_one_le___of_normalized_eef7dfa1951c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:06.114427+00:00
-- url     : https://prove2.me/theorems/d3823c2a-1bde-53a8-8ba7-d3e14399b139
-- title:
--   P2 M De Giorgi one le   of normalized eef7dfa1951c: P2 M De Giorgi one le   of normalized eef7dfa1951c
-- statement:
--   The P2 M De Giorgi one le   of normalized eef7dfa1951c construction uses the P2 M De Giorgi one le   of normalized eef7dfa1951c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L167-L170
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L167-L170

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

theorem P2M_DeGiorgi_one_le___of_normalized_eef7dfa1951c
    (A : NormalizedEllipticCoeff d (ball (0 : E) 1)) :
    1 ≤ A.1.Λ := by sorry

alias «DeGiorgi».«one_le_Λ_of_normalized» := P2M_DeGiorgi_one_le___of_normalized_eef7dfa1951c
