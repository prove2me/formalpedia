-- Prove2me | Theorems.hex_a5.hex_10.Thm_DirectedGlobalMincut_Sampling_direct_tree_sampling_j_respect
-- name    : DirectedGlobalMincut.Sampling.direct_tree_sampling_j_respect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:06:00.102055+00:00
-- url     : https://prove2.me/theorems/a510f4d3-700d-4247-bb41-6545be075899
-- title:
--   Direct tree sampling $j$-respects $S$ w.p. $\ge (j+1-x(\delta^{in}(S)))/j$
-- statement:
--   $j$-respecting trees from a point of the arborescence polytope.
--
--   Let $x$ lie in the arborescence polytope $\mathcal A_r$ of $G$. Then there is a finite probability distribution $(c_i,U_i)_{i\le k}$ on spanning $r$-arborescences with the following properties.
--
--   1. Its marginals are exactly $x$.
--   2. For every rooted cut $S$ (nonempty, $r\notin S$) and every integer $j\ge1$, a sampled tree $U$ crosses $S$ at most $j$ times ($U$ "$j$-respects" $S$) with probability
--   $$\Pr\big[\,|U\cap\delta^{\mathrm{in}}(S)|\le j\,\big]\ \ge\ \frac{j+1-x(\delta^{\mathrm{in}}(S))}{j}.$$
--
--   For $j=1$ this is the bound $\Pr[X=1]\ge2-\mathbb E[X]$ used in the proof of Theorem 1.1. For larger $j$ it gives the analogous guarantee for $j$-respecting trees. For example, a cut with $x(\delta^{\mathrm{in}}(S))<2$ is $2$-respected with probability greater than $1/2$, so trees $2$-respect cuts up to twice the minimum value, which a $1$-respecting recovery cannot handle.
--
--   **Formalization Note** The inequality is stated multiplied out: $(j+1)-x(\delta^{\mathrm{in}}(S))\le j\cdot\Pr[\,|U\cap\delta^{\mathrm{in}}(S)|\le j\,]$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'Since X >= 1 is an integer, E[X] >= 2 - Pr[X = 1]' (the case j = 1); generalized to j-respecting trees sampled from a convex decomposition of x in A_r; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem direct_tree_sampling_j_respect {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧ (∀ e, ∑ i, c i * incidence (U i) e = x e) ∧
      ∀ S, IsRootedCut r S → ∀ j : ℕ, 1 ≤ j →
        (j + 1 : ℝ) - ∑ e ∈ G.enteringArcs S, x e ≤
          j * ∑ i, c i * (if (U i ∩ G.enteringArcs S).card ≤ j then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
