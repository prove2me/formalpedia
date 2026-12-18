-- Prove2me | Theorems.hex_96.hex_54.Thm_DynApproxIdx_Main_native_persistent_lce_link
-- name    : DynApproxIdx.Main.native_persistent_lce_link
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T08:47:12.710134+00:00
-- url     : https://prove2.me/theorems/9654723c-5c28-5d0c-8bc1-f74f9600c9ef
-- title:
--   Physical persistent LCE execution from native fragment splitting
-- statement:
--   Assuming the bounded native splitter, the persistent LCE program runs inside any host word-RAM program at sufficiently wide word size. Register 22 holds the exact bounded LCE on return. The program preserves the non-scratch frame, input, output and coin cursor, and obeys its time bound and the prefix occupancy bound.
-- source:
--   Derived native implementation lemma for the persistent string interface of Dynamic Approximate Text Indexing, using the canonical mission definitions NativeLiteralSliceEqual and NativePersistentLCE.

import Definitions.hex_ad.hex_c7.Def_DynApproxIdx_Main_NativePersistentLCE

open DynApproxIdx.Main

theorem DynApproxIdx.Main.native_persistent_lce_link : NativeFragmentSplit.Specification → NativePersistentLCE.Physical := by sorry
