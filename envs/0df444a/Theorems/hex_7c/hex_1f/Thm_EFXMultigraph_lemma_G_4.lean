-- Prove2me | Theorems.hex_7c.hex_1f.Thm_EFXMultigraph_lemma_G_4
-- name    : EFXMultigraph.lemma_G_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:09.115578+00:00
-- url     : https://prove2.me/theorems/7c1fecc6-05c9-5f0a-9342-ed11a5b4626f
-- title:
--   Lemma G.4 — under FP1–FP5, a resenter p ≠ k with a_{p,q} ≺_p A_p(X) ∪ X_p yields complete EFX in polynomial time
-- statement:
--   Lemma G.4 (arXiv:2606.18665v1, p. 61). Consider $X$ satisfying FP1–FP5. If there is $p\to q$ with $p\ne k$, $q$ the most-resented agent of $p$ and $a_{p,q}\prec_pA_p(X)\cup X_p$, we can construct a complete EFX allocation in polynomial time.
--
--   Differences from the source:
--   - reading: "we can construct ... in polynomial time" with no machine model fixed (valuation comparisons treated as elementary, pp. 7, 11, 34) → PolyTimeFrom / PolyTimeEFXFrom: one value-oracle program, fixed before the instance, receiving the multigraph, the unit-bundle tables and the allocation, reads valuations only through value queries v_i(S) and makes at most p(n+m) queries for a fixed polynomial p; bookkeeping between queries is not counted; reason: the source gives no bit encoding of real-valued cancelable valuations; a unit-cost value oracle is the model its algorithms use (each comparison is two queries)
--   - reading: agent holds (exactly / at most) one unit bundle → HoldsExactlyOneUnit: X_x = a_{x,j} or X_x = b_{j,x} for some j ≠ x; HoldsAtMostOneUnit: additionally X_x = ∅ allowed; reason: Definition 2.4 lists the unit bundles an agent may hold; an agent's bundle consists of whole unit bundles
--   - reading: agent k possesses (has / holds) a_{k,j} → Possesses: a_{k,j} ≠ ∅ and X_k ∩ E_{k,j} = a_{k,j}; reason: an empty unit bundle (e.g. a_{k,j} = ∅ for non-adjacent k, j) is not something an agent holds; otherwise 'k possesses a_{k,j}' would hold for every non-neighbour j
-- source:
--   arXiv:2606.18665v1, Lemma G.4, p. 61 (PDF 61)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma G.4 (arXiv:2606.18665v1, p. 61). Consider an allocation `X` satisfying FP1–FP5. If there is
`p → q` with `p ≠ k`, `q` the most-resented agent of `p` and `a_{p,q} ≺_p A_p(X) ∪ X_p`, we can
construct a complete EFX allocation in polynomial time. -/
theorem lemma_G_4 :
    PolyTimeEFXFrom fun n m I U X =>
      ∃ k u v : Fin n, FP1to5 U X k u v ∧ ∃ p q : Fin n, Resents U X p q ∧ p ≠ k ∧
        MostResents U X p q ∧ I.v p (U.a p q) < I.v p (Aset U X p ∪ X p) := by sorry

end EFXMultigraph
