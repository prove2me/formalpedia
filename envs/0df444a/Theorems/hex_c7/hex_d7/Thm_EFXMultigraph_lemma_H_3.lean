-- Prove2me | Theorems.hex_c7.hex_d7.Thm_EFXMultigraph_lemma_H_3
-- name    : EFXMultigraph.lemma_H_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:04:45.427093+00:00
-- url     : https://prove2.me/theorems/c7d77c81-0170-5c3b-88ab-3a21f2ead3de
-- title:
--   Lemma H.3 — main case G admits a complete EFX allocation
-- statement:
--   Lemma H.3 (arXiv:2606.18665v1, p. 67). If we are in main case G, we can construct a complete EFX allocation.
--
--   Differences from the source:
--   - reading: "we can construct a complete EFX allocation" (no running-time claim) → ∃ Y, IsCompleteEFX I.v Y; reason: the statement claims a constructive existence without a complexity bound; in Lean the conclusion is existence of the allocation
--   - reading: main cases of Definition 3.3 with "four agents i, j, k, ℓ" (A, C, G) and "three agents i, j, k" (F); "k does not have a_{k,j}" → InMainCaseX: simple height-one, none of the preceding conditions, and the case condition; the agents of conditions A, C, G and F are pairwise distinct; 'has' is Possesses (nonempty a_{k,j} held exactly); reason: Lemma 6.1, the 'Not Case A' paragraph (p. 17) and Definition 8.1 say 'four distinct agents'; update F1 (Def. G.2) gives k and j different bundles
-- source:
--   arXiv:2606.18665v1, Lemma H.3, p. 67 (PDF 67)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma H.3 (arXiv:2606.18665v1, p. 67). If we are in main case G, we can construct a complete EFX
allocation. -/
theorem lemma_H_3 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseG U X) :
    ∃ Y : Alloc n m, IsCompleteEFX I.v Y := by sorry

end EFXMultigraph
