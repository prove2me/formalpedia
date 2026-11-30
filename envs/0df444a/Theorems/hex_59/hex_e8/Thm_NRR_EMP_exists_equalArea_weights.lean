-- Prove2me | Theorems.hex_59.hex_e8.Thm_NRR_EMP_exists_equalArea_weights
-- name    : NRR.EMP.exists_equalArea_weights
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:24:04.142137+00:00
-- url     : https://prove2.me/theorems/59e8dc42-d66c-5589-924c-2a497499aba5
-- title:
--   EMP: exists equal Area weights
-- statement:
--   **Existence of equal‑area power weights.** For a planar convex body `K`, `n > 0`
--   pairwise‑distinct sites `s`, there exist additive weights `w : Fin n → ℝ` whose restricted
--   power cells all carry the average area `K.area / n`, i.e. `EMP.IsEqualAreaWeight K s w`.
--
--   Derived directly from the isolated optimal‑transport core theorem
--   `EMP.powerDiagram_equalArea_weights_exists_core`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightsExistence.lean#L45-L49
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightsExistence.lean#L45-L49

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_7a.hex_34.Def_NRR_EMP_OptimalTransportCore
import Definitions.hex_38.hex_40.Def_NRR_EMP_EqualAreaWeightsExistence
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.EMP.exists_equalArea_weights
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) :
    ∃ w : Fin n → ℝ, EMP.IsEqualAreaWeight K s w := by sorry
