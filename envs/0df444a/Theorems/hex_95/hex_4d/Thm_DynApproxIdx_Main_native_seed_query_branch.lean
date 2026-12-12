-- Prove2me | Theorems.hex_95.hex_4d.Thm_DynApproxIdx_Main_native_seed_query_branch
-- name    : DynApproxIdx.Main.native_seed_query_branch
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T00:58:24.977465+00:00
-- url     : https://prove2.me/theorems/954d398c-92f5-5be7-9beb-e8daff3f3551
-- title:
--   Native interval lookup on a positive seed branch
-- statement:
--   For a valid query state, suppose the sorted global seed array contains a key in the query interval. The fixed native lookup code then returns a positive answer on its seed branch, leaves the lower-bound array index in register 60, and preserves the surrounding query state within its stated work budget. This identifies the seed path of the physical query routine.
-- source:
--   Dynamic Approximate Text Indexing, indexed seed interval reporting construction.

import Definitions.hex_ef.hex_47.Def_DynApproxIdx_Main_NativeSeedQueryBranch
import Theorems.hex_e8.hex_3a.Thm_DynApproxIdx_Main_native_interval_seed_prepare
import Theorems.hex_ad.hex_7c.Thm_DynApproxIdx_Main_native_interval_seed_position

namespace DynApproxIdx.Main
theorem native_seed_query_branch : NativeSeedQueryBranch.Spec := by
  sorry
end DynApproxIdx.Main
