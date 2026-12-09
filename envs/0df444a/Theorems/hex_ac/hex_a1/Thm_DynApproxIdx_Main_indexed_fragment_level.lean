-- Prove2me | Theorems.hex_ac.hex_a1.Thm_DynApproxIdx_Main_indexed_fragment_level
-- name    : DynApproxIdx.Main.indexed_fragment_level
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:10:32.30523+00:00
-- url     : https://prove2.me/theorems/aca1b3d7-b059-5560-a3da-26e7b38a3ea0
-- title:
--   Exact intrinsic fragment-level queries from two arrays per parse layer
-- statement:
--   Each interval query obtains exactly its intrinsic canonical-cover height from two native-addressable natural arrays per layer. The total stored entries are at most twice the number of passes times one plus the pattern length. The supplied three scans compute exactly the mathematical endpoint arrays, including runs that extend past either endpoint.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5 and 7, Lemma 7.14: computing the intrinsic fragment-level oracle supplied to the balanced monotone range decomposition of the query pattern.

import Definitions.hex_26.hex_02.Def_DynApproxIdx_Main_FragmentOracleIndex

namespace DynApproxIdx.Main

theorem indexed_fragment_level (w : List ParseSymbol) (ops : List FragmentPass) :
    (∀ l r : ℕ, l≤r → r≤w.length →
      indexedFragmentLevel (makeFragmentOracleIndex w ops) l r = fragmentLevel (layerSlice w l r) ops) ∧
    ((makeFragmentOracleIndex w ops).map (fun row => row.lower.size+row.upper.size)).sum ≤
      2*(w.length+1)*ops.length ∧
    ∀ op : FragmentPass, scanFragmentOracleRow op w=makeFragmentOracleRow op w := by sorry

end DynApproxIdx.Main
