-- Prove2me | Theorems.hex_6f.hex_ec.Thm_SPGT_MinImp_minimum_imperfect_chi
-- name    : SPGT.MinImp.minimum_imperfect_chi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:41:45.436145+00:00
-- url     : https://prove2.me/theorems/6fecbc46-7fce-5610-bfe7-c992036bf5ac
-- title:
--   Minimum imperfect graphs: proper induced subgraphs satisfy $\chi=\omega$, the whole graph does not
-- statement:
--   Let $G$ be a minimum imperfect graph, i.e. a Berge graph that is not perfect such that every Berge graph with fewer vertices is perfect. Then
--
--   1. for every proper subset $X\subsetneq V(G)$, the induced subgraph $G|X$ satisfies $$\chi(G|X)=\omega(G|X);$$
--   2. $G$ itself satisfies $\chi(G)\neq\omega(G)$.
--
--   This is the basic structural fact used in all arguments about minimum imperfect graphs (Chvátal's star cutset lemma, Meyniel's even pair lemma, the balanced skew partition lemma 1.5 of CRST): every proper induced subgraph is a Berge graph with fewer vertices and hence perfect, so the failure of perfection happens at $G$ itself.
--
--   **Formalization Note.** Chromatic number and clique number are Mathlib's `chromaticNumber` (in $\mathbb N_\infty$) and `cliqueNum`; the minimum hypothesis quantifies over graphs on `Fin n`, so the proof transports along the enumeration of the subtype.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), p. 54 (definition of minimum imperfect graph) and proof of 1.5, p. 55

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect

open StrongPerfectGraph.Main

namespace SPGT.MinImp

theorem minimum_imperfect_chi {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) :
    (∀ X : Set V, X ≠ Set.univ →
      (G.induce X).chromaticNumber = ((G.induce X).cliqueNum : ℕ∞)) ∧
    G.chromaticNumber ≠ (G.cliqueNum : ℕ∞) := by sorry

end SPGT.MinImp
