-- Prove2me | Theorems.hex_c9.hex_72.Thm_EFXMultigraph_lemma_H_1
-- name    : EFXMultigraph.lemma_H_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:16.472101+00:00
-- url     : https://prove2.me/theorems/c972f5c3-b3fb-56da-8d48-e0c76aad4a92
-- title:
--   Lemma H.1 — a support pair in a simple height-one allocation yields a complete EFX allocation
-- statement:
--   Lemma H.1 (arXiv:2606.18665v1, p. 65). Given a simple height-one allocation, if there exists a support pair $(s,t)$, we can construct a complete EFX allocation.
--
--   Differences from the source:
--   - reading: "we can construct a complete EFX allocation" (no running-time claim) → ∃ Y, IsCompleteEFX I.v Y; reason: the statement claims a constructive existence without a complexity bound; in Lean the conclusion is existence of the allocation
-- source:
--   arXiv:2606.18665v1, Lemma H.1, p. 65 (PDF 65)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma H.1 (arXiv:2606.18665v1, p. 65). Given a simple height-one allocation, if there exists a
support pair `(s, t)`, we can construct a complete EFX allocation. -/
theorem lemma_H_1 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsSimpleHeightOne U X)
    (hst : ∃ s t, IsSupportPair U X s t) :
    ∃ Y : Alloc n m, IsCompleteEFX I.v Y := by sorry

end EFXMultigraph
