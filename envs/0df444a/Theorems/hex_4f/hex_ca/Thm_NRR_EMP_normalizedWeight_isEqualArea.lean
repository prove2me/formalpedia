-- Prove2me | Theorems.hex_4f.hex_ca.Thm_NRR_EMP_normalizedWeight_isEqualArea
-- name    : NRR.EMP.normalizedWeight_isEqualArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:28:48.441305+00:00
-- url     : https://prove2.me/theorems/4fca6fba-b9db-596d-a167-c222f197afba
-- title:
--   EMP: normalized Weight is Equal Area
-- statement:
--   The selected normalized weight is an equal‑area weight.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeightSelection.lean#L56-L60
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeightSelection.lean#L56-L60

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

theorem NRR.EMP.normalizedWeight_isEqualArea
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) :
    EMP.IsEqualAreaWeight K s (EMP.normalizedWeight K s hn hs) := by sorry
