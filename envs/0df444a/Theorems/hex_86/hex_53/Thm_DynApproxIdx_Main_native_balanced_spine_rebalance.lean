-- Prove2me | Theorems.hex_86.hex_53.Thm_DynApproxIdx_Main_native_balanced_spine_rebalance
-- name    : DynApproxIdx.Main.native_balanced_spine_rebalance
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:36:21.981212+00:00
-- url     : https://prove2.me/theorems/86537ce8-ed06-5059-b4df-48af1f3c6ecf
-- title:
--   Four native rebalancing cases maintain ordered balanced signature trees
-- statement:
--   At one level of a balanced signature tree, let one or two sibling subtrees precede the recursive result in a chosen orientation. A fixed sequence of native record operations gives exactly the joined one- or two-node fragment at the next height, preserves total population, takes at most 39 bounded command steps and allocates at most 26 words. The construction preserves all preexisting arena records.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent path copying and ordered signature dictionaries.

import Definitions.hex_f8.hex_34.Def_DynApproxIdx_Main_NativeSpineRebalance

namespace DynApproxIdx.Main
open DynApproxIdx.Main.SignatureArena

theorem native_balanced_spine_rebalance : NativeSpineRebalanceSpec := by sorry
end DynApproxIdx.Main
