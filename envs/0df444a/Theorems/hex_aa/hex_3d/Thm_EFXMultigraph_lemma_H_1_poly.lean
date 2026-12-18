-- Prove2me | Theorems.hex_aa.hex_3d.Thm_EFXMultigraph_lemma_H_1_poly
-- name    : EFXMultigraph.lemma_H_1_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:07:45.267781+00:00
-- url     : https://prove2.me/theorems/aa3dd111-df69-5b72-9506-a5b1ecbbadb8
-- title:
--   Lemma H.1 (polynomial time)
-- statement:
--   Lemma H.1 in polynomial-time form.
--
--   Let $X$ be a simple height-one allocation (Definition 2.10) with respect to the unit bundles $\{a_{i,j},b_{i,j}\}$, and suppose that $X$ has a support pair $(s,t)$ (Definition 5.2): $s\neq t$ are both non-resented and $X_s\in\{a_{s,t},b_{t,s}\}$. Then
--
--   $$\text{a complete EFX allocation can be computed from } X \text{ with polynomially many value queries.}$$
--
--   If $X$ is in one of the main cases A–F, the corresponding case algorithm applies; otherwise the dumping phase of Lemma H.1 completes $X$ to a complete EFX allocation. The lemma is used in the treatment of main case G (Lemmas H.2 and H.3), where it is applied to allocations obtained after an update and Reduce Trees.
--
--   **Formalization Note.** "Polynomial time" is `PolyTimeEFXFrom`: one value-oracle program, receiving the multigraph, the unit-bundle tables and $X$, making at most $p(n+m)$ value queries for a fixed polynomial $p$.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, Appendix H, Lemma H.1, p. 65

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma H.1 (arXiv:2606.18665v1, p. 65), polynomial-time form: given a simple height-one
allocation with a support pair `(s, t)`, we can construct a complete EFX allocation in polynomial
time. -/
theorem lemma_H_1_poly :
    PolyTimeEFXFrom fun n m I U X => IsSimpleHeightOne U X ∧ ∃ s t, IsSupportPair U X s t := by
  sorry

end EFXMultigraph
