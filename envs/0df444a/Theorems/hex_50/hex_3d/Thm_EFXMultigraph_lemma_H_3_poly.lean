-- Prove2me | Theorems.hex_50.hex_3d.Thm_EFXMultigraph_lemma_H_3_poly
-- name    : EFXMultigraph.lemma_H_3_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:38:16.068196+00:00
-- url     : https://prove2.me/theorems/503d0a7c-c4e7-5b66-ac85-a15d7b020cd7
-- title:
--   Main case G: complete EFX in polynomial time
-- statement:
--   Let $X$ be a simple height-one allocation (Definition 2.10) of a multigraph instance with cancelable valuations which is in main case G of Definition 3.3: none of the main cases A–F applies, and there are four distinct agents $i, j, k, \ell$ with $k \to i$, $\ell \to j$ and
--   $$[C_j(X)\cap E_{j,R_k}] \cup [D_j(X)\setminus E_{j,R_k}] \cup a_{j,k} \succ_j X_j, \qquad [C_i(X)\cap E_{i,R_\ell}] \cup [D_i(X)\setminus E_{i,R_\ell}] \cup a_{i,\ell} \succ_i X_i .$$
--   Then a complete EFX allocation can be constructed in polynomial time: one value-oracle algorithm, receiving the multigraph, the unit-bundle tables and $X$, returns a complete EFX allocation with at most $p(n+m)$ value queries, for a fixed polynomial $p$.
--
--   Lemma H.3 of the paper states the construction; Theorem 3.4 asserts that every main case is handled in polynomial time, which is the form needed for the polynomial-time part of the main theorem.
--
--   **Formalization Note** Stated with the mission's `PolyTimeEFXFrom` (value-oracle cost model).
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Lemma H.3 (p. 67) with Lemmas H.1, H.2 (pp. 65–66); Theorem 3.4 (p. 11)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_H_3_poly : PolyTimeEFXFrom fun n m I U X => InMainCaseG U X := by sorry

end EFXMultigraph
