-- Prove2me | Theorems.hex_a5.hex_95.Thm_DirectedGlobalMincut_Sampling_direct_tree_sampling
-- name    : DirectedGlobalMincut.Sampling.direct_tree_sampling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:59:21.891052+00:00
-- url     : https://prove2.me/theorems/a59548df-978d-5b20-b9b2-cd4cb881d068
-- title:
--   A tree distribution with marginals $x\in\mathcal A_r$ $1$-respects $S$ w.p. $\ge 2-x(\delta^{in}(S))$
-- statement:
--   Sampling a tree directly from a point of the arborescence polytope.
--
--   Let $x$ lie in the arborescence polytope $\mathcal A_r=\operatorname{conv}\{\mathbf 1_T:\ T\text{ a spanning } r\text{-arborescence of } G\}$. Then there is a finite probability distribution $(c_i,U_i)_{i\le k}$ on spanning $r$-arborescences such that:
--
--   1. its marginals are exactly $x$: $\sum_i c_i\mathbf 1_{U_i}(e)=x_e$ for every arc $e$;
--   2. for every rooted cut $S$ (nonempty, $r\notin S$), a tree $U$ drawn from it $1$-respects $S$ with probability at least $2-x(\delta^{\mathrm{in}}(S))$:
--   $$\Pr\big[\,|U\cap\delta^{\mathrm{in}}(S)|=1\,\big]\ \ge\ 2-\sum_{e\in\delta^{\mathrm{in}}(S)}x_e .$$
--
--   In particular, every rooted cut with $x(\delta^{\mathrm{in}}(S))<4/3$ is $1$-respected with probability greater than $2/3$, and if $x\le q$, then $\mathbb E[\mathbf 1_U]\le q$.
--
--   This is the existential counterpart of the sampling step in the proof of Theorem 1.1. That proof reaches $\mathbb E[\mathbf 1_{T_t}]\le(1-2^{-t})q+2^{-t}\mathbf 1_{T_0}$ through $t=O(\log n)$ rounds of Marginal Contraction, and then uses $\mathbb E[X]\ge2-\Pr[X=1]$ for $X=|T_t\cap\delta^{\mathrm{in}}(S)|\ge1$. The remark after Claim 4.1 asks for a step with $\mathbb E[\mathbf 1_{T'}]\le q$ instead of $(\mathbf 1_T+q)/2$. Without running-time constraints such a step exists trivially: sample from a convex decomposition of $x$. The point of the paper's construction is to sample in almost-linear time without computing such a decomposition.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3 ('Since X >= 1 is an integer, E[X] >= 2 - Pr[X = 1]') and the remark after Claim 4.1, p. 6 (E[1_{T'}] <= q instead of (1_T + q)/2); existence version via a direct Caratheodory decomposition of x in A_r; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem direct_tree_sampling {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧ (∀ e, ∑ i, c i * incidence (U i) e = x e) ∧
      ∀ S, IsRootedCut r S →
        2 - ∑ e ∈ G.enteringArcs S, x e ≤ ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
