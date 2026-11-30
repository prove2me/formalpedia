-- Prove2me | Theorems.hex_89.hex_78.Thm_DirectedGlobalMincut_Sampling_direct_tree_sampling_amplified
-- name    : DirectedGlobalMincut.Sampling.direct_tree_sampling_amplified
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:30:19.978167+00:00
-- url     : https://prove2.me/theorems/8978f45a-7829-59d1-b51e-4430090035ce
-- title:
--   $R$ direct tree samples all miss $S$ w.p. $\le (x(\delta^{in}(S))-1)^R$
-- statement:
--   Amplification for trees sampled directly from a point of the arborescence polytope.
--
--   Let $x$ lie in the arborescence polytope $\mathcal A_r$ of $G$. Then there is a finite probability distribution $(c_j,U_j)_{j\le k}$ on spanning $r$-arborescences with the following property. Let $U^{(1)},\dots,U^{(R)}$ be $R$ independent samples from it. Then for every rooted cut $S$ (nonempty, $r\notin S$), the probability that **none** of them $1$-respects $S$ is at most $(x(\delta^{\mathrm{in}}(S))-1)^R$:
--
--   $$\sum_{\sigma:\{1..R\}\to\{1..k\}}\Big(\prod_{i=1}^R c_{\sigma(i)}\Big)\,\Big[\forall i:\ |U_{\sigma(i)}\cap\delta^{\mathrm{in}}(S)|\ne1\Big]\ \le\ \Big(\sum_{e\in\delta^{\mathrm{in}}(S)}x_e-1\Big)^R .$$
--
--   For a near-minimum cut, $x(\delta^{\mathrm{in}}(S))<4/3$, this is below $3^{-R}$. It is the repetition step of the proof of Theorem 1.1 ("repeat independently $O(\log n)$ times") applied to trees with marginals exactly $x$.
--
--   **Formalization Note** The $R$-fold product distribution is written explicitly as a sum over index sequences $\sigma\in\mathrm{Fin}\,R\to\mathrm{Fin}\,k$ weighted by $\prod_i c_{\sigma(i)}$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'Repeat the above independently O(log n) times ... With high probability, one tree 1-respects S*'; amplification for trees sampled from a convex decomposition of x in A_r; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem direct_tree_sampling_amplified {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧
      ∀ S, IsRootedCut r S → ∀ R : ℕ,
        ∑ σ : Fin R → Fin k, (∏ i, c (σ i)) *
          (if ∀ i, ¬ OneRespects G (U (σ i)) S then 1 else 0) ≤
          (∑ e ∈ G.enteringArcs S, x e - 1) ^ R := by sorry

end DirectedGlobalMincut.Sampling
