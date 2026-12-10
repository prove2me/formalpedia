-- Prove2me | Theorems.hex_da.hex_82.Thm_DynApproxIdx_Main_native_switch_fringe_job_pointer
-- name    : DynApproxIdx.Main.native_switch_fringe_job_pointer
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:56:02.43555+00:00
-- url     : https://prove2.me/theorems/da8266fd-b499-5ae6-9e40-62fb4303de38
-- title:
--   Move between adjacent serialized fringe jobs
-- statement:
--   The compiled cursor routine advances or retreats by the eight words of one job record. It preserves all addressable registers and memory except the cursor, never consumes a coin, and retains the input and output.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sequential preparation of two substring fringes.

import Definitions.hex_54.hex_1a.Def_DynApproxIdx_Main_NativeFringeArmPointer

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFringeArmPointer

theorem native_switch_fringe_job_pointer : NativeFringeArmPointer.Spec := by sorry
end DynApproxIdx.Main
