-- Prove2me | Theorems.hex_d0.hex_01.Thm_DynApproxIdx_Main_native_signature_rank_split
-- name    : DynApproxIdx.Main.native_signature_rank_split
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:40:25.064138+00:00
-- url     : https://prove2.me/theorems/d00198f9-c1dd-5e19-bed9-f64d7f1bd91a
-- title:
--   A native program splits a persistent balanced signature tree at an arbitrary ordinal
-- statement:
--   Let a balanced persistent signature tree have height $h$ and let $n$ be any representable ordinal. The fixed native split returns exactly the two trees specified by the measured-sequence split, including null results. Writing $C$ for its abstract split charge, the program takes at most $14h+187C+6$ native steps and allocates at most $3h+123C$ words. Both outputs are balanced and their populations add to the input population. A companion native call concatenates nullable roots and may return the answer in either source register.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent path updates on the balanced sequence and signature dictionary.

import Definitions.hex_af.hex_0d.Def_DynApproxIdx_Main_NativeRankSplit

namespace DynApproxIdx.Main
open DynApproxIdx.Main.SignatureArena

theorem native_signature_rank_split : NativeRankSplitSpec ∧ NativeOptionalAppendSpec := by sorry
end DynApproxIdx.Main
