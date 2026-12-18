-- Prove2me | Theorems.hex_af.hex_f1.Thm_EFXMultigraph_lemma_G_5
-- name    : EFXMultigraph.lemma_G_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:32.753053+00:00
-- url     : https://prove2.me/theorems/aff15a65-6ef4-550c-b4c0-e0d6edb6a2f8
-- title:
--   Lemma G.5 — under FP1–FP5, a violation of FP6 yields complete EFX in polynomial time
-- statement:
--   Lemma G.5 (arXiv:2606.18665v1, p. 61). Consider $X$ satisfying FP1–FP5. If there is $k\to r$ with $X_r\prec_rA_r(X)\cup b_{k,r}$, we can construct a complete EFX allocation in polynomial time.
--
--   Differences from the source:
--   - reading: "we can construct ... in polynomial time" with no machine model fixed (valuation comparisons treated as elementary, pp. 7, 11, 34) → PolyTimeFrom / PolyTimeEFXFrom: one value-oracle program, fixed before the instance, receiving the multigraph, the unit-bundle tables and the allocation, reads valuations only through value queries v_i(S) and makes at most p(n+m) queries for a fixed polynomial p; bookkeeping between queries is not counted; reason: the source gives no bit encoding of real-valued cancelable valuations; a unit-cost value oracle is the model its algorithms use (each comparison is two queries)
--   - reading: agent holds (exactly / at most) one unit bundle → HoldsExactlyOneUnit: X_x = a_{x,j} or X_x = b_{j,x} for some j ≠ x; HoldsAtMostOneUnit: additionally X_x = ∅ allowed; reason: Definition 2.4 lists the unit bundles an agent may hold; an agent's bundle consists of whole unit bundles
--   - reading: agent k possesses (has / holds) a_{k,j} → Possesses: a_{k,j} ≠ ∅ and X_k ∩ E_{k,j} = a_{k,j}; reason: an empty unit bundle (e.g. a_{k,j} = ∅ for non-adjacent k, j) is not something an agent holds; otherwise 'k possesses a_{k,j}' would hold for every non-neighbour j
-- source:
--   arXiv:2606.18665v1, Lemma G.5, p. 61 (PDF 61)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma G.5 (arXiv:2606.18665v1, p. 61). Consider an allocation `X` satisfying FP1–FP5. If there is
`k → r` with `X_r ≺_r A_r(X) ∪ b_{k,r}`, we can construct a complete EFX allocation in polynomial
time. -/
theorem lemma_G_5 :
    PolyTimeEFXFrom fun n m I U X =>
      ∃ k u v : Fin n, FP1to5 U X k u v ∧ ∃ r : Fin n, Resents U X k r ∧
        I.v r (X r) < I.v r (Aset U X r ∪ U.b k r) := by sorry

end EFXMultigraph
