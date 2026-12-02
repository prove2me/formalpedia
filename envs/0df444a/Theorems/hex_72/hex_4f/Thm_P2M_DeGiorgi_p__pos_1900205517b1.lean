-- Prove2me | Theorems.hex_72.hex_4f.Thm_P2M_DeGiorgi_p__pos_1900205517b1
-- name    : P2M_DeGiorgi_p__pos_1900205517b1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:08.077158+00:00
-- url     : https://prove2.me/theorems/724f1e22-c28b-5b3c-8fee-6d65a251875e
-- title:
--   P2 M De Giorgi p  pos 1900205517b1: P2 M De Giorgi p  pos 1900205517b1
-- statement:
--   The P2 M De Giorgi p  pos 1900205517b1 construction uses the P2 M De Giorgi p  pos 1900205517b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L177-L181
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L177-L181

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

theorem P2M_DeGiorgi_p__pos_1900205517b1
    (A : NormalizedEllipticCoeff d (ball (0 : E) 1)) :
    0 < weakHarnackP0 A := by sorry

alias «DeGiorgi».«p₀_pos» := P2M_DeGiorgi_p__pos_1900205517b1
