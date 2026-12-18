-- Prove2me | Theorems.hex_b2.hex_72.Thm_EFXMultigraph_lemma_5_7
-- name    : EFXMultigraph.lemma_5_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:09.400612+00:00
-- url     : https://prove2.me/theorems/b2727660-9686-5cce-a99e-7491bc7c4750
-- title:
--   Lemma 5.7 — two disjoint support pairs yield a complete EFX allocation in polynomial time
-- statement:
--   Lemma 5.7 (arXiv:2606.18665v1, p. 16). Let $X$ be height-one. If there exist two disjoint support pairs, then we can construct a complete EFX allocation in polynomial time.
--
--   Differences from the source:
--   - reading: "we can construct ... in polynomial time" with no machine model fixed (valuation comparisons treated as elementary, pp. 7, 11, 34) → PolyTimeFrom / PolyTimeEFXFrom: one value-oracle program, fixed before the instance, receiving the multigraph, the unit-bundle tables and the allocation, reads valuations only through value queries v_i(S) and makes at most p(n+m) queries for a fixed polynomial p; bookkeeping between queries is not counted; reason: the source gives no bit encoding of real-valued cancelable valuations; a unit-cost value oracle is the model its algorithms use (each comparison is two queries)
-- source:
--   arXiv:2606.18665v1, Lemma 5.7, p. 16 (PDF 16)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 5.7 (arXiv:2606.18665v1, p. 16). Let `X` be a height-one allocation. If there exist two
disjoint support pairs, then we can construct a complete EFX allocation in polynomial time. -/
theorem lemma_5_7 :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s₁ t₁ s₂ t₂ : Fin n, IsSupportPair U X s₁ t₁ ∧ IsSupportPair U X s₂ t₂ ∧
        s₁ ≠ s₂ ∧ s₁ ≠ t₂ ∧ t₁ ≠ s₂ ∧ t₁ ≠ t₂ := by sorry

end EFXMultigraph
