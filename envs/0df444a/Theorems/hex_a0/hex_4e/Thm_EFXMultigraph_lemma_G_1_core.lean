-- Prove2me | Theorems.hex_a0.hex_4e.Thm_EFXMultigraph_lemma_G_1_core
-- name    : EFXMultigraph.lemma_G_1_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:46:40.505381+00:00
-- url     : https://prove2.me/theorems/a04e6a7f-93b2-5bca-9ef4-5f8b541c8958
-- title:
--   Lemma G.1 for three distinct agents
-- statement:
--   Let $X$ be a height-one allocation of a multigraph instance with cancelable valuations, and let $s,t,k$ be three distinct agents such that
--
--   1. $(s,t)$ is a support pair (Definition 5.2);
--   2. $s$ and $t$ do not resent any agent;
--   3. $k$ is non-resented;
--   4. every agent other than $k$ and $t$ holds at most one unit bundle;
--   5. whenever $k$ possesses $a_{k,j}$, we have $(A_j(X)\setminus E_{j,k})\cup a_{k,j}\preceq_j X_j$.
--
--   Then a complete EFX allocation can be constructed in polynomial time.
--
--   This is Lemma G.1 of the paper in the setting where it is used (Lemma G.4): there the three agents are distinct and only $k$ and $t$ may hold more than one unit bundle. The proof applies update rule U1 if possible (then Lemma 5.7 applies), the construction of Lemma 6.1 in main case A, and otherwise the dumping phase of Lemma G.1.
--
--   **Formalization Note** Stated with the mission's `PolyTimeEFXFrom` (value-oracle cost model).
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Lemma G.1 (pp. 57–59)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_1_core :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t k : Fin n, [s, t, k].Nodup ∧ IsSupportPair U X s t ∧
        (∀ y, ¬ Resents U X s y) ∧ (∀ y, ¬ Resents U X t y) ∧ ¬ IsResented U X k ∧
        (∀ x, x ≠ k → x ≠ t → HoldsAtMostOneUnit U X x) ∧
        ∀ j, Possesses I.graph X k j (U.a k j) →
          I.v j ((Aset U X j \ I.graph.Eij j k) ∪ U.a k j) ≤ I.v j (X j) := by sorry

end EFXMultigraph
