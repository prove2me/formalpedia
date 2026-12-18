-- Prove2me | Theorems.hex_b8.hex_65.Thm_EFXMultigraph_lemma_F_1
-- name    : EFXMultigraph.lemma_F_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:34.666122+00:00
-- url     : https://prove2.me/theorems/b8658d80-cbbc-5a2d-8f09-fb83b621f867
-- title:
--   Lemma F.1 — main case E yields a complete EFX allocation in polynomial time
-- statement:
--   Lemma F.1 (arXiv:2606.18665v1, p. 57). If an allocation is in main case E, we can construct a complete EFX allocation in polynomial time.
--
--   Differences from the source:
--   - reading: "we can construct ... in polynomial time" with no machine model fixed (valuation comparisons treated as elementary, pp. 7, 11, 34) → PolyTimeFrom / PolyTimeEFXFrom: one value-oracle program, fixed before the instance, receiving the multigraph, the unit-bundle tables and the allocation, reads valuations only through value queries v_i(S) and makes at most p(n+m) queries for a fixed polynomial p; bookkeeping between queries is not counted; reason: the source gives no bit encoding of real-valued cancelable valuations; a unit-cost value oracle is the model its algorithms use (each comparison is two queries)
--   - reading: main cases of Definition 3.3 with "four agents i, j, k, ℓ" (A, C, G) and "three agents i, j, k" (F); "k does not have a_{k,j}" → InMainCaseX: simple height-one, none of the preceding conditions, and the case condition; the agents of conditions A, C, G and F are pairwise distinct; 'has' is Possesses (nonempty a_{k,j} held exactly); reason: Lemma 6.1, the 'Not Case A' paragraph (p. 17) and Definition 8.1 say 'four distinct agents'; update F1 (Def. G.2) gives k and j different bundles
-- source:
--   arXiv:2606.18665v1, Lemma F.1, p. 57 (PDF 57)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma F.1 (arXiv:2606.18665v1, p. 57). If an allocation is in main case E, we can construct a
complete EFX allocation in polynomial time. -/
theorem lemma_F_1 : PolyTimeEFXFrom fun n m I U X => InMainCaseE U X := by sorry

end EFXMultigraph
