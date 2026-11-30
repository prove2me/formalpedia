-- Prove2me | Theorems.hex_8c.hex_c4.Thm_DirectedGlobalMincut_Sampling_swap_structure_not_arborescence
-- name    : DirectedGlobalMincut.Sampling.swap_structure_not_arborescence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:10:01.956451+00:00
-- url     : https://prove2.me/theorems/8cc4b0af-f7b1-5069-9aa6-f2bbfd8633fb
-- title:
--   A swap structure need not be an arborescence: star $T$ and directed triangle $R$
-- statement:
--   A swap structure need not be an arborescence.
--
--   Let $G$ have vertices $0,1,2,3$ with root $0$, and arcs
--   $$0\to1,\quad 0\to2,\quad 0\to3,\quad 1\to2,\quad 2\to3,\quad 3\to1 .$$
--   Let $T=\{0\to1,0\to2,0\to3\}$ be the star and $R=\{1\to2,2\to3,3\to1\}$ the directed triangle. Then
--
--   1. $T$ is a spanning $0$-arborescence;
--   2. $R$ has exactly one arc entering each non-root vertex and none entering $0$;
--   3. the map $0\to1\mapsto3\to1$, $0\to2\mapsto1\to2$, $0\to3\mapsto2\to3$ is a bijection $\sigma:T\to R$ with $f\in P_T(\sigma(f))$ for every $f$, i.e. a perfect matching of the swap graph $H_{R,T}$;
--   4. $R$ is disjoint from $T$ and is not an arborescence: no arc of $R$ leaves the root.
--
--   This is the integral counterpart of Figure 2 of the source, whose flow routes the arcs among $v_1,v_2,v_3$ to the sinks of the star arcs. By `swap_structure_flow`, $\mathbf 1_R$ is the projection of a demand-satisfying flow on $H_T$, and by `swap_structure_decomposition`, $T+R$ still splits into two arborescences. So the integral flow of Lemma 3.1 can be far from an arborescence even though Algorithm 1 succeeds on it.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.2, remark after Claim 4.1 and Figure 2, p. 6-7 (T a star r -> v1, v2, v3; the auxiliary flow routes the arcs of the pairs {v1,v2}, {v2,v3}, {v1,v3} to the sinks of f1, f2, f3): an integral swap structure R relative to T need not be an arborescence; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem swap_structure_not_arborescence :
    ∃ (G : Graph 4 6) (T R : Finset (Fin 6)) (σ : {f // f ∈ T} → Fin 6),
      IsTree G 0 T ∧ R ⊆ G.arcs ∧ (∀ a ∈ R, G.head a ≠ 0) ∧
      (∀ v, v ≠ 0 → ∃! a, a ∈ R ∧ G.head a = v) ∧ Function.Injective σ ∧
      (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧ (∀ e ∈ R, ∃ f, σ f = e) ∧
      Disjoint T R ∧ ¬ IsTree G 0 R := by sorry

end DirectedGlobalMincut.Sampling
