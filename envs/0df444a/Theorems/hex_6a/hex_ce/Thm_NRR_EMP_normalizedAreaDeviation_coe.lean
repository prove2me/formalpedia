-- Prove2me | Theorems.hex_6a.hex_ce.Thm_NRR_EMP_normalizedAreaDeviation_coe
-- name    : NRR.EMP.normalizedAreaDeviation_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:18:07.188149+00:00
-- url     : https://prove2.me/theorems/6ace7692-034b-5fbc-a27a-766ecc839b0b
-- title:
--   EMP: normalized Area Deviation coe
-- statement:
--   The EMP construction uses the normalized Area Deviation coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedAreaDeviation.lean#L55-L61
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedAreaDeviation.lean#L55-L61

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

theorem NRR.EMP.normalizedAreaDeviation_coe
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (w : EMP.NormalizedWeightSpace n) :
    ((EMP.normalizedAreaDeviation K s hn hs w : EMP.NormalizedWeightSpace n) : Fin n → ℝ) =
      EMP.areaDeviation K s w.1 := by sorry

attribute [defeq] NRR.EMP.normalizedAreaDeviation_coe
