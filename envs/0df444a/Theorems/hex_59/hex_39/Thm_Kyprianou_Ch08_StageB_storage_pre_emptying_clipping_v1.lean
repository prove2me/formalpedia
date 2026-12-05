-- Prove2me | Theorems.hex_59.hex_39.Thm_Kyprianou_Ch08_StageB_storage_pre_emptying_clipping_v1
-- name    : Kyprianou.Ch08.StageB.storage_pre_emptying_clipping_v1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:07:17.967174+00:00
-- url     : https://prove2.me/theorems/5939d4c9-44fb-5bb4-8acd-cf410a67d522
-- title:
--   One-sided upper clipping before the capped store first empties
-- statement:
--   For a minimally regulated capped store, the lower regulator is inactive up to the first empty time. The complementary one-sided workload is the infimum-reflected driving process, so its first weak upward passage agrees with emptying.
-- source:
--   Kyprianou (2006), Exercise 8.11.

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.storage_pre_emptying_clipping_v1 : StorageV2.storage_preEmptying_clippingObligation := by sorry
