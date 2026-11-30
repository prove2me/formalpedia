-- Prove2me | Theorems.hex_77.hex_7d.Thm_DirectedGlobalMincut_Sampling_swap_structure_iff_integral_point
-- name    : DirectedGlobalMincut.Sampling.swap_structure_iff_integral_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:35:57.086256+00:00
-- url     : https://prove2.me/theorems/777db2b6-b345-4117-b116-802e0956c4d6
-- title:
--   Integral points of the Lemma 3.1 cut polytope are exactly the swap structures
-- statement:
--   The integral points of the cut polytope of Lemma 3.1 are exactly the swap structures.
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be a spanning $r$-arborescence, and let $R\subseteq E$ be a set of arcs of $G$. The following are equivalent:
--
--   1. $|R|=n-1$ and $(\mathbf 1_T+\mathbf 1_R)(\delta^-(S))\ge2$ for every rooted cut $S$ (nonempty $S\subseteq V\setminus\{r\}$);
--   2. $R$ is a swap structure for $T$: no arc of $R$ enters $r$, every $v\ne r$ is the head of exactly one arc of $R$, and there is a bijection $\sigma:T\to R$ with $f\in P_T(\sigma(f))$ for every $f\in T$, where $P_T(e)$ is the fundamental path of $e$ in $T$.
--
--   Condition 1 says that $\mathbf 1_R$ satisfies (b) and (c) of Lemma 3.1, which is what the rounded flow of Section 4.4 provides. Together with `cut_polytope_swap_hull`, this identifies both the vertices and the integral points of the polytope with the swap structures of $T$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 3.1 (b)-(c), p. 3, Claim 4.1 (p. 6) and the perfect-matching argument of Claim 4.2 (p. 7): an arc set R satisfies |R| = n-1 and (1_T + 1_R)(delta^-(S)) >= 2 for all rooted S iff R has in-degree one and a perfect swap matching with T; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
open Classical

namespace DirectedGlobalMincut.Sampling

theorem swap_structure_iff_integral_point {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (R : Finset (Fin m)) (hsub : R ⊆ G.arcs) :
    ((∑ e, incidence R e = (n : ℝ) - 1) ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + incidence R e) S) ↔
    ((∀ a ∈ R, G.head a ≠ r) ∧ (∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) ∧
      ∃ σ : {f // f ∈ T} → Fin m, Function.Injective σ ∧
        (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧ (∀ e ∈ R, ∃ f, σ f = e)) := by sorry

end DirectedGlobalMincut.Sampling
