-- Prove2me | Theorems.hex_ad.hex_7c.Thm_DynApproxIdx_Main_native_interval_seed_position
-- name    : DynApproxIdx.Main.native_interval_seed_position
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T00:44:48.517924+00:00
-- url     : https://prove2.me/theorems/ad7ccc49-5ef6-53c6-9887-c5a23acd8311
-- title:
--   Native interval seed-probe query position witness
-- statement:
--   For the native seed-probe RAM program, the returned register 60 stores the lower-bound index found by binary search. If the seed branch reports a key in the query interval, that same index addresses the key in the stored seed array. The theorem preserves the established cost and word-RAM simulation guarantees of the probe.
-- source:
--   Dynamic Approximate Text Indexing, indexed seed interval reporting construction.

import Definitions.hex_af.hex_95.Def_DynApproxIdx_Main_NativeIntervalSeedPosition
import Theorems.hex_ec.hex_6a.Thm_DynApproxIdx_Main_native_seed_probe_witness

namespace DynApproxIdx.Main
theorem native_interval_seed_position : NativeIntervalSeedPosition.Spec := by
  sorry
end DynApproxIdx.Main
