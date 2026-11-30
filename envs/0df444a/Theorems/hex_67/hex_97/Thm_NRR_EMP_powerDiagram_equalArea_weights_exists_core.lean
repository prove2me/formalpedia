-- Prove2me | Theorems.hex_67.hex_97.Thm_NRR_EMP_powerDiagram_equalArea_weights_exists_core
-- name    : NRR.EMP.powerDiagram_equalArea_weights_exists_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:23:19.264835+00:00
-- url     : https://prove2.me/theorems/67975fbc-150d-56fa-92c6-1d000ff14815
-- title:
--   EMP: power Diagram equal Area weights exists core
-- statement:
--   Core semi-discrete optimal transport theorem:
--   for an injective finite site configuration in a positive-area planar convex body,
--   there are power weights whose restricted power cells have equal area.
--   This theorem is the core existence result used by the equal-area weight API.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/OptimalTransportCore.lean#L72-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/OptimalTransportCore.lean#L72-L104

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Definitions.hex_69.hex_ed.Def_NRR_EMP_EqualAreaWeightCoercivity
import Definitions.hex_94.hex_15.Def_NRR_Topology_OutwardFieldZero
import Definitions.hex_7a.hex_34.Def_NRR_EMP_OptimalTransportCore
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.EMP.powerDiagram_equalArea_weights_exists_core
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) :
    ∃ w : Fin n → ℝ, EMP.IsEqualAreaWeight K s w := by sorry
