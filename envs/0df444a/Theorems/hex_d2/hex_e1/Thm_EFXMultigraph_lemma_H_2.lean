-- Prove2me | Theorems.hex_d2.hex_e1.Thm_EFXMultigraph_lemma_H_2
-- name    : EFXMultigraph.lemma_H_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:01:03.898016+00:00
-- url     : https://prove2.me/theorems/d2e156ec-eff6-5f77-9987-835c72738362
-- title:
--   Lemma H.2 — a non-resented k holding a_{k,j} for a non-most-resented j yields a complete EFX allocation
-- statement:
--   Lemma H.2 (arXiv:2606.18665v1, p. 66). In a simple height-one allocation, suppose there are agents $i\to j$ and a non-resented agent $k$ such that $k$ holds $a_{k,j}$ and $j$ is not the most-resented agent of $i$. Then we can construct a complete EFX allocation.
--
--   Differences from the source:
--   - reading: "we can construct a complete EFX allocation" (no running-time claim) → ∃ Y, IsCompleteEFX I.v Y; reason: the statement claims a constructive existence without a complexity bound; in Lean the conclusion is existence of the allocation
--   - reading: agent k possesses (has / holds) a_{k,j} → Possesses: a_{k,j} ≠ ∅ and X_k ∩ E_{k,j} = a_{k,j}; reason: an empty unit bundle (e.g. a_{k,j} = ∅ for non-adjacent k, j) is not something an agent holds; otherwise 'k possesses a_{k,j}' would hold for every non-neighbour j
-- source:
--   arXiv:2606.18665v1, Lemma H.2, p. 66 (PDF 66)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma H.2 (arXiv:2606.18665v1, p. 66). In a simple height-one allocation, suppose there are agents
`i → j` and a non-resented agent `k` such that `k` holds `a_{k,j}` and `j` is not the most-resented
agent of `i`. Then we can construct a complete EFX allocation. -/
theorem lemma_H_2 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsSimpleHeightOne U X)
    (h : ∃ i j k, Resents U X i j ∧ ¬ IsResented U X k ∧ Possesses I.graph X k j (U.a k j) ∧
      ¬ MostResents U X i j) :
    ∃ Y : Alloc n m, IsCompleteEFX I.v Y := by sorry

end EFXMultigraph
