-- Prove2me | Theorems.hex_cf.hex_3f.Thm_EFXMultigraph_lemma_G_1
-- name    : EFXMultigraph.lemma_G_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:10.362592+00:00
-- url     : https://prove2.me/theorems/cf3fdbec-d9f3-55c0-a89a-722e69878cbd
-- title:
--   Lemma G.1 — a support pair of non-resenting agents and a non-resented absorber k yield complete EFX in polynomial time
-- statement:
--   Lemma G.1 (arXiv:2606.18665v1, p. 57). If $X$ is height-one with three agents $s,t,k$ such that $(s,t)$ is a support pair, $s$ and $t$ resent nobody, $k$ is not resented, and $(A_j(X)\setminus E_{j,k})\cup a_{k,j}\preceq_jX_j$ whenever $k$ possesses $a_{k,j}$, then we can construct a complete EFX allocation in polynomial time.
--
--   Differences from the source:
--   - reading: "we can construct ... in polynomial time" with no machine model fixed (valuation comparisons treated as elementary, pp. 7, 11, 34) → PolyTimeFrom / PolyTimeEFXFrom: one value-oracle program, fixed before the instance, receiving the multigraph, the unit-bundle tables and the allocation, reads valuations only through value queries v_i(S) and makes at most p(n+m) queries for a fixed polynomial p; bookkeeping between queries is not counted; reason: the source gives no bit encoding of real-valued cancelable valuations; a unit-cost value oracle is the model its algorithms use (each comparison is two queries)
--   - reading: agent k possesses (has / holds) a_{k,j} → Possesses: a_{k,j} ≠ ∅ and X_k ∩ E_{k,j} = a_{k,j}; reason: an empty unit bundle (e.g. a_{k,j} = ∅ for non-adjacent k, j) is not something an agent holds; otherwise 'k possesses a_{k,j}' would hold for every non-neighbour j
-- source:
--   arXiv:2606.18665v1, Lemma G.1, p. 57 (PDF 57)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma G.1 (arXiv:2606.18665v1, p. 57). If `X` is height-one with three agents `s, t, k` such that
`(s, t)` is a support pair, `s` and `t` resent nobody, `k` is not resented, and whenever `k`
possesses `a_{k,j}`, `(A_j(X) \ E_{j,k}) ∪ a_{k,j} ⪯_j X_j`, then we can construct a complete EFX
allocation in polynomial time. -/
theorem lemma_G_1 :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t k : Fin n, IsSupportPair U X s t ∧ (∀ y, ¬ Resents U X s y) ∧
        (∀ y, ¬ Resents U X t y) ∧ ¬ IsResented U X k ∧
        ∀ j, Possesses I.graph X k j (U.a k j) →
          I.v j ((Aset U X j \ I.graph.Eij j k) ∪ U.a k j) ≤ I.v j (X j) := by sorry

end EFXMultigraph
