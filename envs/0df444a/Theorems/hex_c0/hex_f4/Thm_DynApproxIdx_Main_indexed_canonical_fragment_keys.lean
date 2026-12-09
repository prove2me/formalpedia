-- Prove2me | Theorems.hex_c0.hex_f4.Thm_DynApproxIdx_Main_indexed_canonical_fragment_keys
-- name    : DynApproxIdx.Main.indexed_canonical_fragment_keys
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:12:08.781508+00:00
-- url     : https://prove2.me/theorems/c0f49fd7-f098-5a05-9eaa-a3d6e035de8f
-- title:
--   Retrieve an exact context-independent substring key from its parse endpoints
-- statement:
--   With two stored edge descriptors and two parent endpoints per position and pass, indexed substring extraction returns exactly the public context-independent cover. Its key has at most 2h plus the final layer size entries. The arrays have at most n+4(n+1)h entries, and all four arrays are produced by scans, with no suffix re-parsing needed in the builder.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, context-insensitive recompression decomposition for substring comparisons.

import Definitions.hex_4c.hex_36.Def_DynApproxIdx_Main_IndexedFragmentKeys

namespace DynApproxIdx.Main
open DynApproxIdx.Main.IndexedFragmentKeys

theorem indexed_canonical_fragment_keys (w : List ParseSymbol) (ops : List FragmentPass) :
    (∀ l r, l≤r → r≤w.length →
      key (build w ops) l r = fragmentCover 0 (layerSlice w l r) ops) ∧
    (∀ l r, (key (build w ops) l r).length≤2*ops.length+(topLayer w ops).length) ∧
    cells (build w ops) ≤ w.length+4*(w.length+1)*ops.length ∧
    ∀ op, scanRow op w=makeRow op w := by sorry
end DynApproxIdx.Main
