-- Prove2me | Theorems.hex_ce.hex_ad.Thm_EFXMultigraph_lemma_H_1_dump_poly
-- name    : EFXMultigraph.lemma_H_1_dump_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:07:45.763866+00:00
-- url     : https://prove2.me/theorems/ceadb9c9-945b-577d-8d48-ceb51abfd379
-- title:
--   Lemma H.1 (dumping phase, polynomial time)
-- statement:
--   This is the dumping phase in the proof of Lemma H.1 (main case G), in polynomial-time form.
--
--   Let $X$ be a simple height-one allocation (Definition 2.10) for the unit bundles $\{a_{i,j},b_{i,j}\}$, and suppose that $X$ is past main cases C, D, E and F, i.e. none of the conditions of these main cases (Definition 3.3) holds. Suppose further that $X$ has a support pair $(s,t)$ (Definition 5.2): $s\neq t$ are non-resented and $X_s\in\{a_{s,t},b_{t,s}\}$. Then
--
--   $$\text{a complete EFX allocation can be computed from } X \text{ with polynomially many value queries.}$$
--
--   The algorithm allocates every unallocated unit bundle by the dumping rules (i)–(vi) of Lemma H.1: roots (non-resented agents) receive bundles from edges towards other roots and towards children, and the bundles on edges between two children are split between the roots of their trees, agent $s$, and a second root of non-zero height (which exists since main case D does not apply). Main cases C, E and F not applying is exactly what guarantees that no agent strongly envies another one afterwards.
--
--   **Formalization Note.** "Polynomial time" is `PolyTimeEFXFrom`: one value-oracle program, receiving the multigraph, the unit-bundle tables and $X$, making at most $p(n+m)$ value queries for a fixed polynomial $p$.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, Appendix H, Lemma H.1 (dumping phase and its correctness), pp. 65-66

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- The dumping phase of Lemma H.1 (arXiv:2606.18665v1, pp. 65–66): in a simple height-one
allocation with a support pair `(s, t)` that is past main cases C, D, E and F, the remaining unit
bundles can be dumped so that the result is a complete EFX allocation, in polynomial time. -/
theorem lemma_H_1_dump_poly :
    PolyTimeEFXFrom fun n m I U X =>
      IsSimpleHeightOne U X ∧ ¬ CondC U X ∧ ¬ CondD U X ∧ ¬ CondE U X ∧ ¬ CondF U X ∧
        ∃ s t, IsSupportPair U X s t := by sorry

end EFXMultigraph
