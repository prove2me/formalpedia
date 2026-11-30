-- Prove2me | Theorems.hex_6c.hex_c9.Thm_NRR_EMP_continuous_normalizedAreaDeviation
-- name    : NRR.EMP.continuous_normalizedAreaDeviation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:22:12.920958+00:00
-- url     : https://prove2.me/theorems/6cc9c742-ee2e-5572-b30d-fcfcfea3f16c
-- title:
--   EMP: continuous normalized Area Deviation
-- statement:
--   The normalized deviation map is continuous.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedAreaDeviation.lean#L64-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedAreaDeviation.lean#L64-L69

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.continuous_normalizedAreaDeviation
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) :
    Continuous (EMP.normalizedAreaDeviation K s hn hs) := by sorry
