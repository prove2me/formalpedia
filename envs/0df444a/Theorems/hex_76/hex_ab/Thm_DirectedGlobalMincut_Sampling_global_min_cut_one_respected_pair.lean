-- Prove2me | Theorems.hex_76.hex_ab.Thm_DirectedGlobalMincut_Sampling_global_min_cut_one_respected_pair
-- name    : DirectedGlobalMincut.Sampling.global_min_cut_one_respected_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:29:04.375148+00:00
-- url     : https://prove2.me/theorems/76abe8c1-19ef-5dd1-ab2d-9036f2aae5a4
-- title:
--   Arborescences in $G$ and $G^{\mathrm{rev}}$ 1-respecting a global min cut near every global min cut
-- statement:
--   Two arborescences, one in $G$ and one in its reverse, suffice to 1-respect a global minimum cut near every global minimum cut.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with nonnegative arc weights $w$, let $r\in V$, and suppose spanning $r$-arborescences exist in $G$ and in the reverse graph $G^{\mathrm{rev}}$. Let $\lambda>0$ satisfy $w(\delta^-(S))\ge\lambda$ for every cut $\emptyset\ne S\subsetneq V$. Then there are a spanning $r$-arborescence $T$ of $G$ and a spanning $r$-arborescence $T'$ of $G^{\mathrm{rev}}$ such that, for every cut $S$ with $w(\delta^-(S))=\lambda$:
--
--   1. if $r\notin S$, there is a cut $S'\subseteq S$ with $w(\delta^-(S'))=\lambda$ and $|T\cap\delta^-_G(S')|=1$;
--   2. if $r\in S$, there is a cut $S'\supseteq S$ with $w(\delta^-(S'))=\lambda$ and $|T'\cap\delta^-_{G^{\mathrm{rev}}}(V\setminus S')|=1$.
--
--   This is the existence form of the reduction in Theorem 1.1 from global to rooted minimum cuts. A minimum cut avoiding $r$ is a rooted cut of $G$. One containing $r$ has its complement as a rooted cut of $G^{\mathrm{rev}}$ of the same weight. In each case `every_min_cut_contains_one_respected` provides a 1-respected minimum cut nearby, which Theorem 2.1 can recover.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: the global minimum cut either avoids r, a rooted cut of G, or contains r, a rooted cut of the reverse graph; sample arborescences in both and apply Theorem 2.1); existence form with the exact guess; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem global_min_cut_one_respected_pair {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsCut S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀)
    (T₁ : Finset (Fin m)) (hT₁ : IsTree (reverseGraph G) r T₁) :
    ∃ T T', IsTree G r T ∧ IsTree (reverseGraph G) r T' ∧
      ∀ S, IsCut S → ∑ e ∈ G.enteringArcs S, w e = lam →
        (r ∉ S → ∃ S' ⊆ S, IsCut S' ∧ ∑ e ∈ G.enteringArcs S', w e = lam ∧
            OneRespects G T S') ∧
        (r ∈ S → ∃ S', S ⊆ S' ∧ IsCut S' ∧ ∑ e ∈ G.enteringArcs S', w e = lam ∧
            OneRespects (reverseGraph G) T' (Finset.univ \ S')) := by sorry

end DirectedGlobalMincut.Sampling
