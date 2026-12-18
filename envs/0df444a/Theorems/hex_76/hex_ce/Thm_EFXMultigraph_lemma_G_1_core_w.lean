-- Prove2me | Theorems.hex_76.hex_ce.Thm_EFXMultigraph_lemma_G_1_core_w
-- name    : EFXMultigraph.lemma_G_1_core_w
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:39:06.046158+00:00
-- url     : https://prove2.me/theorems/76cea3e2-270a-5337-8bf1-3855fdb00fdd
-- title:
--   Lemma G.1 (dumping with a support pair), with $k$ not possessing $a_{k,t}$
-- statement:
--   Let $X$ be a height-one allocation of a multigraph instance with cancelable valuations, and let $s,t,k$ be three distinct agents such that
--
--   1. $(s,t)$ is a support pair of $X$ (both are non-resented and $X_s\subseteq E_{s,t}$, i.e. $X_s\in\{a_{s,t},b_{t,s}\}$);
--   2. neither $s$ nor $t$ resents any agent;
--   3. $k$ is not resented;
--   4. $k$ does not possess $a_{k,t}$, i.e. it is not the case that $\emptyset\ne a_{k,t}=X_k\cap E_{k,t}$;
--   5. whenever $k$ possesses $a_{k,j}$ (that is, $a_{k,j}\neq\emptyset$ and $X_k\cap E_{k,j}=a_{k,j}$),
--   $$\bigl(A_j(X)\setminus E_{j,k}\bigr)\cup a_{k,j}\ \preceq_j\ X_j .$$
--
--   Then a complete EFX allocation can be constructed in polynomial time (in the value-oracle model: one uniform algorithm reading the multigraph, the unit-bundle tables and $X$, using polynomially many value queries).
--
--   This is Lemma G.1 of the source with the additional hypothesis 4. Without it the dumping phase of the source's proof can fail: if $k$ possesses $a_{k,t}$ and $t$ holds a unit bundle $a_{t,y}$ of an edge $E_{t,y}$ to a resented agent $y$, rules (ii) and (v) give $k$ both $a_{k,t}$ and $b_{t,y}$ while $t$ only gets $b_{k,t}$ besides $a_{t,y}$, and $t$ may strongly envy $k$ (an explicit five-agent additive instance is given in the mission discussion). Hypothesis 4 holds where the lemma is applied (Lemma G.4: by FP3, $k$ possesses $a_{k,p'}$ only for $p'=u\ne t$). The source's hypothesis that every agent other than $k,t$ holds at most one unit bundle is not needed and is dropped.
--
--   **Formalization Note** Possession is `Possesses I.graph X k j (U.a k j)` (Definition 5.1 context); `Aset U X j` is $A_j(X)$; polynomial time is `PolyTimeEFXFrom`.
-- source:
--   arXiv:2606.18665v1, Appendix G, Lemma G.1 and its proof (pp. 57–59); hypothesis 4 holds in Lemma G.4 by FP3 (p. 59–60)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_1_core_w :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t k : Fin n, [s, t, k].Nodup ∧ IsSupportPair U X s t ∧
        (∀ y, ¬ Resents U X s y) ∧ (∀ y, ¬ Resents U X t y) ∧ ¬ IsResented U X k ∧
        ¬ Possesses I.graph X k t (U.a k t) ∧
        ∀ j, Possesses I.graph X k j (U.a k j) →
          I.v j ((Aset U X j \ I.graph.Eij j k) ∪ U.a k j) ≤ I.v j (X j) := by sorry

end EFXMultigraph
