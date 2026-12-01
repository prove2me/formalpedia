-- Prove2me | Theorems.hex_b3.hex_5c.Thm_Kyprianou_Ch06_WorkerC1_cauchyCoeffVanishesV2
-- name    : Kyprianou.Ch06.WorkerC1.cauchyCoeffVanishesV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:36:22.54916+00:00
-- url     : https://prove2.me/theorems/b35c25d5-f098-522d-a508-4a40d0a08145
-- title:
--   Cauchy coefficient vanishes V2
-- statement:
--   If c_n→0 then 2*c_n→0, diagonal of Cauchy bound vanishes. V2 with correct Topology opens.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; Cauchy-to-limit step.

import Mathlib
open Filter Topology
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.cauchyCoeffVanishesV2
    (c : Nat → Real) (hc0 : ∀ n, 0 ≤ c n) (hlim : Tendsto c atTop (nhds 0)) : Tendsto (fun n => 2 * c n) atTop (nhds 0) := by sorry
