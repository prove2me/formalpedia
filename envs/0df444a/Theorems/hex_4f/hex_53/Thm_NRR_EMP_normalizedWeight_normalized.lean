-- Prove2me | Theorems.hex_4f.hex_53.Thm_NRR_EMP_normalizedWeight_normalized
-- name    : NRR.EMP.normalizedWeight_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:28:48.434518+00:00
-- url     : https://prove2.me/theorems/4f53c2ed-318d-5be8-9fb3-7ba1fc8baef5
-- title:
--   EMP: normalized Weight normalized
-- statement:
--   The selected normalized weight is normalized (`∑ i, w i = 0`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeightSelection.lean#L63-L67
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeightSelection.lean#L63-L67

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

theorem NRR.EMP.normalizedWeight_normalized
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) :
    EMP.WeightNormalized (EMP.normalizedWeight K s hn hs) := by sorry
