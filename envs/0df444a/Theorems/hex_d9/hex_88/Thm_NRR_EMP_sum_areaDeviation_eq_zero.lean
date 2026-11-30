-- Prove2me | Theorems.hex_d9.hex_88.Thm_NRR_EMP_sum_areaDeviation_eq_zero
-- name    : NRR.EMP.sum_areaDeviation_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:06:45.782461+00:00
-- url     : https://prove2.me/theorems/d9885c33-42ac-59c8-b997-11b4e7b0324c
-- title:
--   EMP: sum area Deviation eq zero
-- statement:
--   **Zero‑sum deviation.** With distinct sites and at least one site, the deviation vector
--   has zero total mass.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/AreaVectorTarget.lean#L77-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/AreaVectorTarget.lean#L77-L87

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.sum_areaDeviation_eq_zero
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hn : 0 < n) (hs : Function.Injective s) :
    ∑ i, EMP.areaDeviation K s w i = 0 := by sorry
