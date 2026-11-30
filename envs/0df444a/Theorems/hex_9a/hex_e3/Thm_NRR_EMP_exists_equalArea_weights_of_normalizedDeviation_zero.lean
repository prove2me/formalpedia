-- Prove2me | Theorems.hex_9a.hex_e3.Thm_NRR_EMP_exists_equalArea_weights_of_normalizedDeviation_zero
-- name    : NRR.EMP.exists_equalArea_weights_of_normalizedDeviation_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:26:55.730139+00:00
-- url     : https://prove2.me/theorems/9ae36946-9c29-4f48-b660-6547df52d444
-- title:
--   EMP: exists equal Area weights of normalized Deviation zero
-- statement:
--   Any zero of the normalized deviation map supplies the unrestricted existence theorem.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedAreaDeviation.lean#L90-L97
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedAreaDeviation.lean#L90-L97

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

theorem NRR.EMP.exists_equalArea_weights_of_normalizedDeviation_zero
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (hzero : ∃ w : EMP.NormalizedWeightSpace n,
      ((EMP.normalizedAreaDeviation K s hn hs w : EMP.NormalizedWeightSpace n) : Fin n → ℝ) = 0) :
    ∃ w : Fin n → ℝ, EMP.IsEqualAreaWeight K s w := by sorry
