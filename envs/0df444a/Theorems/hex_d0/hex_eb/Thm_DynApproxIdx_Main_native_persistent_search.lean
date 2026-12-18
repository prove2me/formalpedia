-- Prove2me | Theorems.hex_d0.hex_eb.Thm_DynApproxIdx_Main_native_persistent_search
-- name    : DynApproxIdx.Main.native_persistent_search
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T08:42:00.771343+00:00
-- url     : https://prove2.me/theorems/d0ebb8d9-445c-5001-913c-cb09bcc1135c
-- title:
--   Bounded RAM execution of persistent LCE search from literal slice equality
-- statement:
--   Assume the native literal slice equality command satisfies its bounded natural-number execution contract on persistent parse directories. Then the specified persistent LCE search command returns the exact common prefix length capped by the search limit N in at most (literal work + 14) times ceil(log₂(N+1)) plus three command steps. It preserves the input and output, modifies only allowed scratch registers and temporary cells, and meets the compiler register-room condition.
-- source:
--   Derived correctness lemma for the mission command DynApproxIdx.Main.NativePersistentLCE.program, applying the existing literal slice equality contract to the persistent text comparisons required by Dynamic Approximate Text Indexing.

import Definitions.hex_ad.hex_c7.Def_DynApproxIdx_Main_NativePersistentLCE

open DynApproxIdx.Main

theorem DynApproxIdx.Main.native_persistent_search : NativeLiteralSliceEqual.Natural → NativePersistentLCE.Natural := by sorry
