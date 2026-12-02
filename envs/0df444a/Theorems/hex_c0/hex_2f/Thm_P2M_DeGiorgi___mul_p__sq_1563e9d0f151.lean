-- Prove2me | Theorems.hex_c0.hex_2f.Thm_P2M_DeGiorgi___mul_p__sq_1563e9d0f151
-- name    : P2M_DeGiorgi___mul_p__sq_1563e9d0f151
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:47:08.05052+00:00
-- url     : https://prove2.me/theorems/c02f0e6c-3505-5273-82a9-c0ae044b4456
-- title:
--   P2 M De Giorgi   mul p  sq 1563e9d0f151: P2 M De Giorgi   mul p  sq 1563e9d0f151
-- statement:
--   The P2 M De Giorgi   mul p  sq 1563e9d0f151 construction uses the P2 M De Giorgi   mul p  sq 1563e9d0f151 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L207-L216
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakHarnack.lean#L207-L216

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

theorem P2M_DeGiorgi___mul_p__sq_1563e9d0f151
    (A : NormalizedEllipticCoeff d (ball (0 : E) 1)) :
    A.1.Λ * weakHarnackP0 A ^ 2 = c_crossover' d ^ 2 := by sorry

alias «DeGiorgi».«Λ_mul_p₀_sq» := P2M_DeGiorgi___mul_p__sq_1563e9d0f151
