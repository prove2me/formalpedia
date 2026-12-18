-- Prove2me | Theorems.hex_91.hex_fc.Thm_EFXMultigraph_lemma_7_5
-- name    : EFXMultigraph.lemma_7_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:34.247095+00:00
-- url     : https://prove2.me/theorems/91fcd47d-1179-596c-a997-39786387cfd4
-- title:
--   Lemma 7.5 — a support pair with single unit bundles outside t yields complete EFX in polynomial time
-- statement:
--   Lemma 7.5 (arXiv:2606.18665v1, p. 20). Given a height-one $X$, if there is a support pair $(s,t)$ such that every agent except $t$ has exactly one unit bundle and $s$ resents nobody, we can construct a complete EFX allocation in polynomial time.
--
--   Differences from the source:
--   - reading: "we can construct ... in polynomial time" with no machine model fixed (valuation comparisons treated as elementary, pp. 7, 11, 34) → PolyTimeFrom / PolyTimeEFXFrom: one value-oracle program, fixed before the instance, receiving the multigraph, the unit-bundle tables and the allocation, reads valuations only through value queries v_i(S) and makes at most p(n+m) queries for a fixed polynomial p; bookkeeping between queries is not counted; reason: the source gives no bit encoding of real-valued cancelable valuations; a unit-cost value oracle is the model its algorithms use (each comparison is two queries)
--   - reading: agent holds (exactly / at most) one unit bundle → HoldsExactlyOneUnit: X_x = a_{x,j} or X_x = b_{j,x} for some j ≠ x; HoldsAtMostOneUnit: additionally X_x = ∅ allowed; reason: Definition 2.4 lists the unit bundles an agent may hold; an agent's bundle consists of whole unit bundles
-- source:
--   arXiv:2606.18665v1, Lemma 7.5, p. 20 (PDF 20)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 7.5 (arXiv:2606.18665v1, p. 20). Given a height-one allocation `X`, if there is a support
pair `(s, t)` such that every agent except `t` has exactly one unit bundle and `s` does not resent
any agent, we can construct a complete EFX allocation in polynomial time. -/
theorem lemma_7_5 :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t : Fin n, IsSupportPair U X s t ∧
        (∀ x, x ≠ t → HoldsExactlyOneUnit U X x) ∧ ∀ y, ¬ Resents U X s y := by sorry

end EFXMultigraph
