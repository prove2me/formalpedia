-- Prove2me | Theorems.hex_d2.hex_5d.Thm_NRR_EMP_normalizedWeight_unique
-- name    : NRR.EMP.normalizedWeight_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:28:51.652487+00:00
-- url     : https://prove2.me/theorems/d25dbf54-762e-5bda-8140-855ba0b23fd7
-- title:
--   EMP: normalized Weight unique
-- statement:
--   **Canonicity.** Any equal‑area normalized weight equals the selected normalized weight,
--   by the subsingleton property of normalized equal‑area weights.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeightSelection.lean#L71-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeightSelection.lean#L71-L80

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_c0.hex_1b.Def_NRR_EMP_EqualAreaWeightsUniqueness
import Definitions.hex_d9.hex_19.Def_NRR_EMP_NormalizedWeights
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.EMP.normalizedWeight_unique
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    {w : Fin n → ℝ}
    (hw : EMP.IsEqualAreaWeight K s w)
    (hnorm : EMP.WeightNormalized w) :
    w = EMP.normalizedWeight K s hn hs := by sorry
