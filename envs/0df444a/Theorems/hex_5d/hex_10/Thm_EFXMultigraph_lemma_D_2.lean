-- Prove2me | Theorems.hex_5d.hex_10.Thm_EFXMultigraph_lemma_D_2
-- name    : EFXMultigraph.lemma_D_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:10.1405+00:00
-- url     : https://prove2.me/theorems/5d1034af-3743-5acb-97bc-563155c96b6a
-- title:
--   Lemma D.2 — the main-case-C witness structure yields complete EFX in polynomial time
-- statement:
--   Lemma D.2 (arXiv:2606.18665v1, p. 45). Suppose $X$ is height-one and there are agents $i,j,k,\ell$ with $\ell\to j$, $k$ weak most-resenting $i$, only $\ell$ possibly holding more than one unit bundle, and $D_j(X)\cup a_{j,k}\succ_jX_j$. Then we can construct a complete EFX allocation in polynomial time.
--
--   Differences from the source:
--   - reading: "we can construct ... in polynomial time" with no machine model fixed (valuation comparisons treated as elementary, pp. 7, 11, 34) → PolyTimeFrom / PolyTimeEFXFrom: one value-oracle program, fixed before the instance, receiving the multigraph, the unit-bundle tables and the allocation, reads valuations only through value queries v_i(S) and makes at most p(n+m) queries for a fixed polynomial p; bookkeeping between queries is not counted; reason: the source gives no bit encoding of real-valued cancelable valuations; a unit-cost value oracle is the model its algorithms use (each comparison is two queries)
--   - reading: agent holds (exactly / at most) one unit bundle → HoldsExactlyOneUnit: X_x = a_{x,j} or X_x = b_{j,x} for some j ≠ x; HoldsAtMostOneUnit: additionally X_x = ∅ allowed; reason: Definition 2.4 lists the unit bundles an agent may hold; an agent's bundle consists of whole unit bundles
-- source:
--   arXiv:2606.18665v1, Lemma D.2, p. 45 (PDF 45)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma D.2 (arXiv:2606.18665v1, p. 45). Suppose `X` is height-one and there are agents
`i, j, k, ℓ` with `ℓ → j`, `k` weak most-resenting `i`, only `ℓ` possibly holding more than one unit
bundle, and `D_j(X) ∪ a_{j,k} ≻_j X_j`. Then we can construct a complete EFX allocation in
polynomial time. -/
theorem lemma_D_2 :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ i j k l : Fin n, Resents U X l j ∧ WeakMostResents U X k i ∧
        (∀ x, x ≠ l → HoldsAtMostOneUnit U X x) ∧ I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) := by sorry

end EFXMultigraph
