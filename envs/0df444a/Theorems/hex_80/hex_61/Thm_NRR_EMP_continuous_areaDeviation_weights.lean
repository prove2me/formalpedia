-- Prove2me | Theorems.hex_80.hex_61.Thm_NRR_EMP_continuous_areaDeviation_weights
-- name    : NRR.EMP.continuous_areaDeviation_weights
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:10:42.070289+00:00
-- url     : https://prove2.me/theorems/80619e9c-ffc7-57ab-a494-bf644ecffa79
-- title:
--   EMP: continuous area Deviation weights
-- statement:
--   **Fixed‑site weight‑continuity of the deviation map.** With sites `s` fixed and pairwise
--   distinct (`hs`), the map `w ↦ EMP.areaDeviation K s w` is continuous in the weights.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/AreaVectorTarget.lean#L91-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/AreaVectorTarget.lean#L91-L94

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.continuous_areaDeviation_weights
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (hs : Function.Injective s) :
    Continuous fun w : Fin n → ℝ => EMP.areaDeviation K s w := by sorry
