-- Prove2me | Theorems.hex_9a.hex_21.Thm_EFXMultigraph_lemma_G_1_core_v2
-- name    : EFXMultigraph.lemma_G_1_core_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:56:35.033619+00:00
-- url     : https://prove2.me/theorems/9a218366-f7b4-5c75-a960-454159fb4655
-- title:
--   Lemma G.1 (label-robust possession hypotheses)
-- statement:
--   This is **Lemma G.1** for three distinct agents, with the possession hypotheses in label-robust form.
--
--   Let $X$ be a height-one allocation and let $s,t,k$ be distinct agents such that
--
--   1. $(s,t)$ is a support pair;
--   2. $s$ and $t$ resent nobody;
--   3. $k$ is not resented;
--   4. if $k$ possesses $a_{k,t}$, then $a_{k,t}=b_{t,k}$ as sets;
--   5. for every agent $j$: if $k$ possesses $a_{k,j}$ and $a_{k,j}\neq b_{j,k}$, then
--   $$\bigl(A_j(X)\setminus E_{j,k}\bigr)\cup a_{k,j}\preceq_j X_j .$$
--
--   Then a complete EFX allocation can be constructed in polynomial time.
--
--   When $a_{k,j}=b_{j,k}$ (hence $b_{k,j}=a_{j,k}$), the set $X_k\cap E_{k,j}$ is simultaneously $k$'s $a$-bundle and $j$'s $b$-bundle, so the dumping rules of the paper give the same allocation as when $k$ does not possess $a_{k,j}$; the paper's argument for that case applies. Hypothesis 4 excludes genuine possession of $a_{k,t}$, which is the configuration where the dumping phase of the paper fails (see lemma_G_1_core_w).
--
--   This lemma is used in Lemma G.4.
--
--   **Formalization Note** Compared with lemma_G_1_core_w, hypotheses 4 and 5 are weakened in the coincidence case $a_{k,j}=b_{j,k}$.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, Appendix G, pp. 57–59, Lemma G.1 (as used in Lemma G.4, p. 61)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_1_core_v2 :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t k : Fin n, [s, t, k].Nodup ∧ IsSupportPair U X s t ∧
        (∀ y, ¬ Resents U X s y) ∧ (∀ y, ¬ Resents U X t y) ∧ ¬ IsResented U X k ∧
        (Possesses I.graph X k t (U.a k t) → U.a k t = U.b t k) ∧
        ∀ j, Possesses I.graph X k j (U.a k j) → U.a k j ≠ U.b j k →
          I.v j ((Aset U X j \ I.graph.Eij j k) ∪ U.a k j) ≤ I.v j (X j) := by sorry

end EFXMultigraph
